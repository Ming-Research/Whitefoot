module

public import Whitefoot.StateProof.Bounds.Contents

/-!
# The two folds of a join (piece 7 of part L8's proofs)

`join_eq` writes a join as `joinBounds` over the two folds of its definition:
`joinVersion` gives each root whose version differs a joined version, and
`joinPlace` makes the joined value of each place those roots have.

`versions_fold` says what the first fold leaves (`Versions`): each such root
has its joined version. `places_fold` says what the second records
(`Recorded`): each bounded value is of a place (`PlaceAt`), with the place's
value at the fork and at the end of each input the basis keeps. The joined
value of a place reads the joined version of its root whole, is the length of
the run that read refers to, or is a measure of a read of it along a path
(`JoinedAt`), so two places whose joined values
are one node are one place (`JoinedAt.inj`). `Bounds/Join.lean` puts the two
together.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Bounds

open JoinStages (versionsOf placesOf mem_joinRemaining joinedVer_inj)

variable {σ : StateSetting}

/-! ## The join, by its stages -/

theorem join_eq {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat} {first : State σ}
    {rest : List (Nat × State σ)} (hl : liveInputs σ inputs = (i, first) :: rest)
    (hne : (joinRemaining σ inputs).isEmpty = false) :
    joinWhole σ j fork inputs = joinBounds σ j fork (joinRemaining σ inputs) (placesOf j fork inputs first).2.1
      (placesOf j fork inputs first).2.2 (placesOf j fork inputs first).1 := by
  simp only [Kernel.joinWhole, placesOf, versionsOf, hl, hne, Bool.false_eq_true, ↓reduceIte]

/-! ## The inputs the basis keeps -/

theorem joinRemaining_unique {inputs : List (State σ)} {i : Nat} {s s' : State σ}
    (h : (i, s) ∈ joinRemaining σ inputs) (h' : (i, s') ∈ joinRemaining σ inputs) : s' = s :=
  Option.some.inj ((mem_joinRemaining.1 h').1.symm.trans (mem_joinRemaining.1 h).1)

/-! ## What the bounds leave of a state -/

theorem joinBounds_aliases (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (barred : List String) (st : State σ) :
    (joinBounds σ j fork inputs bs barred st).aliases = st.aliases := by
  have hc : ∀ (s : State σ) id r, (s.carry id r).aliases = s.aliases := by
    intro s id r
    unfold State.carry
    split <;> rfl
  unfold Kernel.joinBounds
  dsimp only
  rw [foldl_preserves State.aliases]
  intro st' a
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  cases c <;> cases k <;> simp only [hc, addFact_aliases]

/-! ## The joined versions -/

theorem lookup_mem_nodup {r ver : String} : ∀ (l : List (String × String)), (l.map (·.1)).Nodup →
    (r, ver) ∈ l → l.lookup r = some ver
  | [], _, h => by cases h
  | (a, b) :: l, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e
      simp
    · have hne : (r == a) = false := by
        have : r ≠ a := fun e => hn.1 (e ▸ List.mem_map.2 ⟨(r, ver), h, rfl⟩)
        simpa using this
      rw [List.lookup_cons, hne]
      exact lookup_mem_nodup l hn.2 h

/-- What the first fold leaves: the base state with the joined versions. -/
structure Versions (j : String) (inputs : List (State σ)) (B T : State σ) (done : List (String × String)) :
    Prop where
  nodes : ∀ n ∈ B.nodes, n ∈ T.nodes
  new : ∀ n ∈ T.nodes, n ∈ B.nodes ∨ ∃ x ∈ done, n.name = j ++ " " ++ x.1
  aliases : T.aliases = B.aliases
  names : T.names = B.names
  known : T.known = B.known
  facts : T.facts = B.facts
  carried : T.carried = B.carried
  tys : ∀ x, x.startsWith (j ++ " ") = false → T.tyOf x = B.tyOf x
  made : ∀ x ∈ done, ∀ ty, B.tyOf x.2 = some ty → T.rootVer x.1 = some (j ++ " " ++ x.1) ∧
    (⟨j ++ " " ++ x.1, .ver (.joined j (inputs.map fun s => (s.rootVer x.1).getD x.2)), ty⟩ : SNode σ) ∈ T.nodes

theorem versions_fold {j : String} {inputs : List (State σ)} {B : State σ}
    (hB : ∀ n ∈ B.nodes, n.name.startsWith (j ++ " ") = false) :
    ∀ (l done : List (String × String)) (T : State σ), ((done ++ l).map (·.1)).Nodup →
      (∀ x ∈ l, x.2.startsWith (j ++ " ") = false) →
      Versions j inputs B T done → Versions j inputs B (l.foldl (joinVersion j inputs) T) (done ++ l)
  | [], done, T, _, _, h => by simpa using h
  | (r, ver) :: l, done, T, hn, hv, h => by
    have hvs := hv (r, ver) List.mem_cons_self
    have hrd : ∀ x ∈ done, x.1 ≠ r := by
      intro x hx e
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) r (List.mem_map.2 ⟨(r, ver), List.mem_cons_self, rfl⟩) e
    have hstep : Versions j inputs B (joinVersion j inputs T (r, ver)) (done ++ [(r, ver)]) := by
      unfold joinVersion joinedVer
      dsimp only
      have hT : T.tyOf ver = B.tyOf ver := h.tys ver hvs
      cases ht : T.tyOf ver with
      | none =>
        refine { nodes := h.nodes, new := fun n hn => ?_, aliases := h.aliases, names := h.names,
                 known := h.known, facts := h.facts, carried := h.carried, tys := h.tys, made := ?_ }
        · rcases h.new n hn with h1 | ⟨x, hx, e⟩
          · exact Or.inl h1
          · exact Or.inr ⟨x, List.mem_append.2 (Or.inl hx), e⟩
        · intro x hx ty hty
          rcases List.mem_append.1 hx with hx | hx
          · exact h.made x hx ty hty
          · rw [List.mem_singleton.1 hx] at hty
            rw [← hT, ht] at hty
            cases hty
      | some ty =>
        dsimp only
        have hfree : T.has (j ++ " " ++ r) = false := by
          cases hh : T.has (j ++ " " ++ r)
          · rfl
          · exfalso
            obtain ⟨n, hn, e⟩ := node_of_has hh
            rcases h.new n hn with h1 | ⟨x, hx, e'⟩
            · have h2 := hB n h1
              rw [e, jv_starts] at h2
              cases h2
            · exact hrd x hx (joinedVer_inj (e'.symm.trans e))
        have hnodes := addNode_nodes T (j ++ " " ++ r)
          (.ver (.joined j (inputs.map fun s => (s.rootVer r).getD ver))) ty hfree
        have hfields : ∀ (S : State σ) (k : NodeKind), (S.addNode (j ++ " " ++ r) k ty).names = S.names ∧
            (S.addNode (j ++ " " ++ r) k ty).known = S.known ∧
            (S.addNode (j ++ " " ++ r) k ty).carried = S.carried := by
          intro S k
          unfold State.addNode
          split <;> exact ⟨rfl, rfl, rfl⟩
        refine { nodes := fun n hn => ?_, new := fun n hn => ?_, aliases := ?_, names := ?_, known := ?_,
                 facts := ?_, carried := ?_, tys := fun x hx => ?_, made := ?_ }
        · rw [setRoot_nodes, hnodes]
          exact List.mem_cons_of_mem _ (h.nodes n hn)
        · rw [setRoot_nodes, hnodes] at hn
          rcases List.mem_cons.1 hn with e | hn
          · exact Or.inr ⟨(r, ver), List.mem_append.2 (Or.inr List.mem_cons_self), by rw [e]⟩
          · rcases h.new n hn with h1 | ⟨x, hx, e⟩
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_append.2 (Or.inl hx), e⟩
        · exact (addNode_aliases T _ _ _).trans h.aliases
        · exact (hfields T _).1.trans h.names
        · exact (hfields T _).2.1.trans h.known
        · exact (addNode_facts T _ _ _).trans h.facts
        · exact (hfields T _).2.2.trans h.carried
        · rw [setRoot_tyOf, addNode_tyOf_ne]
          · exact h.tys x hx
          · intro e
            rw [e, jv_starts] at hx
            cases hx
        · intro x hx ty' hty
          rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨h1, h2⟩ := h.made x hx ty' hty
            refine ⟨?_, ?_⟩
            · rw [setRoot_rootVer_ne _ _ (hrd x hx), addNode_rootVer]
              exact h1
            · rw [setRoot_nodes, hnodes]
              exact List.mem_cons_of_mem _ h2
          · have hx' := List.mem_singleton.1 hx
            subst hx'
            have e : ty = ty' := by
              have h1 := hT.symm.trans ht
              rw [hty] at h1
              exact (Option.some.inj h1).symm
            subst e
            refine ⟨setRoot_rootVer_self _ _ _, ?_⟩
            rw [setRoot_nodes, hnodes]
            exact List.mem_cons_self
    rw [List.foldl_cons]
    have h2 := versions_fold hB l (done ++ [(r, ver)]) (joinVersion j inputs T (r, ver))
      (by simpa using hn) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hstep
    simpa using h2

/-! ## The places -/

/-- What of a root a place is: its value, the length of the run its reference
refers to, or a measure of the part at a path. -/
inductive PlacePart where
  | value
  | length
  | measure (p : SPath) (m : String)

/-- A place: its root and what of it the place is. -/
abbrev Key := String × PlacePart

/-- The value a state names of a place, `none` where it names none. -/
def valueAt (s : State σ) : Key → Option String
  | (r, .value) => (s.rootVer r).bind s.valueOf
  | (r, .length) => (s.rootVer r).bind s.extentOf?
  | (r, .measure p m) => (s.rootVer r).bind fun e => s.measureAt? e p m

/-- The joined value a join gives a place, by its node in a state. -/
def JoinedAt (j : String) (T : State σ) : Key → String → Prop
  | (r, .value), x => ∃ t, (⟨x, .val (.read (j ++ " " ++ r) []), t⟩ : SNode σ) ∈ T.nodes
  | (r, .length), x => ∃ y t, (⟨y, .val (.read (j ++ " " ++ r) []), t⟩ : SNode σ) ∈ T.nodes ∧
      (⟨x, .val (.extent y), σ.int 64 false⟩ : SNode σ) ∈ T.nodes
  | (r, .measure p m), x => ∃ y t, (⟨y, .val (.read (j ++ " " ++ r) p), t⟩ : SNode σ) ∈ T.nodes ∧
      (⟨x, .val (.measure y m), σ.int 64 false⟩ : SNode σ) ∈ T.nodes

/-- What the second fold records of a place. -/
structure PlaceAt (j : String) (fork : State σ) (rem : List (Nat × State σ)) (roots : List (String × String))
    (T : State σ) (k : Key) (b : Bounded) : Prop where
  root : ∃ ver, (k.1, ver) ∈ roots
  joined : JoinedAt j T k b.v
  x0 : b.x0 = valueAt fork k
  ends : ∀ i s, (i, s) ∈ rem → ∃ e, valueAt s k = some e ∧ s.readPlain e = true ∧ b.ends.lookup i = some e

theorem JoinedAt.grow {j : String} {T T' : State σ} {k : Key} {x : String} (h : JoinedAt j T k x)
    (hg : ∀ n ∈ T.nodes, n ∈ T'.nodes) : JoinedAt j T' k x := by
  obtain ⟨r, _ | _ | ⟨p, m⟩⟩ := k
  · obtain ⟨t, h⟩ := h
    exact ⟨t, hg _ h⟩
  · obtain ⟨y, t, h1, h2⟩ := h
    exact ⟨y, t, hg _ h1, hg _ h2⟩
  · obtain ⟨y, t, h1, h2⟩ := h
    exact ⟨y, t, hg _ h1, hg _ h2⟩

/-- Two places with one joined value are one place. -/
theorem JoinedAt.inj {j : String} {J : State σ} (hJ : J.WellFormed = true) {k k' : Key} {x : String}
    (h : JoinedAt j J k x) (h' : JoinedAt j J k' x) : k = k' := by
  obtain ⟨r, _ | _ | ⟨p, m⟩⟩ := k <;> obtain ⟨r', _ | _ | ⟨p', m'⟩⟩ := k'
  · obtain ⟨t, h⟩ := h
    obtain ⟨t', h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp only [NodeKind.val.injEq, SVal.read.injEq] at e
    rw [joinedVer_inj e.1]
  · obtain ⟨t, h⟩ := h
    obtain ⟨y', t', _, h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨t, h⟩ := h
    obtain ⟨y', t', _, h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨y, t, _, h⟩ := h
    obtain ⟨t', h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨y, t, h1, h2⟩ := h
    obtain ⟨y', t', h1', h2'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h2 h2' rfl)
    simp only [NodeKind.val.injEq, SVal.extent.injEq] at e
    subst e
    have e := congrArg SNode.kind (node_unique hJ h1 h1' rfl)
    simp only [NodeKind.val.injEq, SVal.read.injEq] at e
    rw [joinedVer_inj e.1]
  · obtain ⟨y, t, _, h⟩ := h
    obtain ⟨y', t', _, h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨y, t, _, h⟩ := h
    obtain ⟨t', h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨y, t, _, h⟩ := h
    obtain ⟨y', t', _, h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp at e
  · obtain ⟨y, t, h1, h2⟩ := h
    obtain ⟨y', t', h1', h2'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h2 h2' rfl)
    simp only [NodeKind.val.injEq, SVal.measure.injEq] at e
    obtain ⟨ey, em⟩ := e
    subst ey
    subst em
    have e := congrArg SNode.kind (node_unique hJ h1 h1' rfl)
    simp only [NodeKind.val.injEq, SVal.read.injEq] at e
    rw [joinedVer_inj e.1, e.2]

/-- The places recorded so far, each of a place already passed. -/
structure Recorded (j : String) (fork : State σ) (rem : List (Nat × State σ)) (roots : List (String × String))
    (T : State σ) (bs : List Bounded) (D : Key → Prop) : Prop where
  each : ∀ b ∈ bs, ∃ k, D k ∧ PlaceAt j fork rem roots T k b
  apart : bs.Pairwise fun a b => a.v ≠ b.v

theorem Recorded.weaken {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T T' : State σ} {bs : List Bounded} {D D' : Key → Prop}
    (h : Recorded j fork rem roots T bs D) (hg : ∀ n ∈ T.nodes, n ∈ T'.nodes) (hD : ∀ k, D k → D' k) :
    Recorded j fork rem roots T' bs D' :=
  ⟨fun b hb => by
    obtain ⟨k, hk, hp⟩ := h.each b hb
    exact ⟨k, hD k hk, hp.root, hp.joined.grow hg, hp.x0, hp.ends⟩, h.apart⟩

theorem Recorded.add {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T T' J : State σ} {bs : List Bounded} {D : Key → Prop} {k : Key} {b : Bounded}
    (h : Recorded j fork rem roots T bs D) (hg : ∀ n ∈ T.nodes, n ∈ T'.nodes) (hJ : J.WellFormed = true)
    (hle : ∀ n ∈ T'.nodes, n ∈ J.nodes) (hk : ¬ D k) (hb : PlaceAt j fork rem roots T' k b) :
    Recorded j fork rem roots T' (bs ++ [b]) fun k' => D k' ∨ k' = k := by
  have h' := h.weaken (D' := D) hg fun _ h => h
  refine ⟨fun c hc => ?_, ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨k', hk', hp⟩ := h'.each c hc
      exact ⟨k', Or.inl hk', hp⟩
    · rw [List.mem_singleton.1 hc]
      exact ⟨k, Or.inr rfl, hb⟩
  · rw [List.pairwise_append]
    refine ⟨h.apart, by simp, fun c hc d hd e => ?_⟩
    rw [List.mem_singleton.1 hd] at e
    obtain ⟨k', hk', hp⟩ := h'.each c hc
    have h1 := hp.joined.grow hle
    rw [e] at h1
    exact hk (JoinedAt.inj hJ h1 (hb.joined.grow hle) ▸ hk')

/-- Where no input is left out of a place's values, each has its own. -/
theorem ends_of {rem : List (Nat × State σ)} (hu : ∀ i s s', (i, s) ∈ rem → (i, s') ∈ rem → s' = s)
    (val : State σ → Option String)
    (h : (rem.filterMap fun (i, s) => (val s).bind fun e =>
      if s.readPlain e then some (i, e) else none).length = rem.length) :
    ∀ i s, (i, s) ∈ rem → ∃ e, val s = some e ∧ s.readPlain e = true ∧
      (rem.filterMap fun (i, s) => (val s).bind fun e =>
        if s.readPlain e then some (i, e) else none).lookup i = some e := by
  intro i s hs
  obtain ⟨e, h1, h2⟩ := lookup_ends (fun (q : Nat × State σ) => (val q.2).bind fun e =>
      if q.2.readPlain e then some (q.1, e) else none) (by
    intro q p hq
    cases hv : val q.2 with
    | none => rw [hv] at hq; cases hq
    | some e =>
      rw [hv] at hq
      simp only [Option.bind_some] at hq
      split at hq
      · cases hq
        rfl
      · cases hq) rem h hs fun s' h' => hu i s s' hs h'
  dsimp only at h1
  cases hv : val s with
  | none => rw [hv] at h1; cases h1
  | some e' =>
    rw [hv] at h1
    simp only [Option.bind_some] at h1
    split at h1
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      rw [h1.2] at hr
      exact ⟨e, by rw [h1.2], hr, h2⟩
    · cases h1

/-- What the second fold takes of the join it is in. -/
structure Around (j : String) (fork : State σ) (rem : List (Nat × State σ)) (roots : List (String × String))
    (T J : State σ) : Prop where
  wf : J.WellFormed = true
  unique : ∀ i s s', (i, s) ∈ rem → (i, s') ∈ rem → s' = s
  nonempty : rem ≠ []
  kept : ∀ i s, (i, s) ∈ rem → ∀ n ∈ s.nodes, n ∈ J.nodes
  made : ∀ x ∈ roots, ∃ ty ins, T.tyOf x.2 = some ty ∧ T.rootVer x.1 = some (j ++ " " ++ x.1) ∧
    (⟨j ++ " " ++ x.1, .ver (.joined j ins), ty⟩ : SNode σ) ∈ T.nodes ∧
    ∀ i s, (i, s) ∈ rem → ∀ u, s.rootVer x.1 = some u → s.tyOf u = some ty
  projected : ∀ r, (T.projectionOf r).isSome = true → ∀ i s, (i, s) ∈ rem → ∀ k : Key, k.1 = r → valueAt s k = none
  inputs : ∀ i s, (i, s) ∈ rem → s.WellFormed = true

theorem grown_bindingPlace (j : String) (fork : State σ) (rem : List (Nat × State σ)) (r : String) (ty : σ.Ty)
    (st : State σ) (bs : List Bounded) (barred : List String) :
    Grown st (bindingPlace j fork rem (st, bs, barred) r ty).1 := by
  unfold bindingPlace bindingEnds joinedVer
  dsimp only
  split
  · split
    · exact grown_readInto _ _ _ _
    · exact Grown.refl _
  · exact Grown.refl _

theorem grown_lengthPlace (j : String) (fork : State σ) (rem : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) : Grown acc.1 (lengthPlace j fork rem r acc).1 := by
  obtain ⟨st, bs, barred⟩ := acc
  unfold lengthPlace joinedVer
  dsimp only
  split
  · split
    · exact (grown_readInto _ _ _ _).trans (grown_addValue _ _ _ _)
    · exact Grown.refl _
  · exact Grown.refl _

theorem grown_measurePlace (j : String) (fork : State σ) (rem : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) (x : SPath × String) : Grown acc.1 (measurePlace j fork rem r acc x).1 := by
  obtain ⟨st, bs, barred⟩ := acc
  obtain ⟨p, m⟩ := x
  unfold measurePlace measureEnds joinedVer
  dsimp only
  split
  · exact (grown_readInto _ _ _ _).trans (grown_measureRead _ _ _ _)
  · exact Grown.refl _

theorem grown_placed {α : Type} {g : JoinPlaced σ → α → JoinPlaced σ} (hg : ∀ s a, Grown s.1 (g s a).1) :
    ∀ (l : List α) (s : JoinPlaced σ), Grown s.1 (l.foldl g s).1
  | [], s => Grown.refl s.1
  | a :: l, s => (hg s a).trans (grown_placed hg l (g s a))

theorem grown_joinPlace (j : String) (fork : State σ) (rem : List (Nat × State σ)) (acc : JoinPlaced σ)
    (x : String × String) : Grown acc.1 (joinPlace j fork rem acc x).1 := by
  obtain ⟨st, bs, barred⟩ := acc
  obtain ⟨r, ver⟩ := x
  unfold joinPlace
  dsimp only
  cases st.tyOf ver with
  | none => exact Grown.refl _
  | some ty =>
    exact (grown_bindingPlace j fork rem r ty st bs barred).trans
      ((grown_lengthPlace j fork rem r _).trans (grown_placed (grown_measurePlace j fork rem r) _ _))

/-- A root whose place every input kept has a value of is read by no
capture. -/
theorem Around.plain {j : String} {fork : State σ} {rem : List (Nat × State σ)} {roots : List (String × String)}
    {T J cur : State σ} (h : Around j fork rem roots T J) (hg : Grown T cur) {k : Key}
    (hk : ∀ i s, (i, s) ∈ rem → ∃ e, valueAt s k = some e) : cur.projectionOf k.1 = none := by
  rw [hg.projectionOf]
  cases hp : T.projectionOf k.1 with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨⟨i, s⟩, l, hl⟩ := List.exists_cons_of_ne_nil h.nonempty
    have hm : (i, s) ∈ rem := by rw [hl]; exact List.mem_cons_self
    obtain ⟨e, he⟩ := hk i s hm
    rw [h.projected k.1 (by rw [hp]; rfl) i s hm k rfl] at he
    cases he

theorem bindingPlace_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J st : State σ} (h : Around j fork rem roots T J) (hg : Grown T st)
    {r ver : String} (hr : (r, ver) ∈ roots) (ty : σ.Ty) {bs : List Bounded} (barred : List String)
    {D : Key → Prop} (hD : ¬ D (r, .value)) (hrec : Recorded j fork rem roots st bs D)
    (hle : Below (bindingPlace j fork rem (st, bs, barred) r ty).1 J) :
    Recorded j fork rem roots (bindingPlace j fork rem (st, bs, barred) r ty).1
      (bindingPlace j fork rem (st, bs, barred) r ty).2.1 fun k => D k ∨ k = (r, .value) := by
  unfold bindingPlace bindingEnds joinedVer at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hty
    rw [ite_eq_left hty] at hle
    split
    · rename_i hlen
      rw [ite_eq_left hlen] at hle
      dsimp only at hle ⊢
      have hends := ends_of h.unique (fun s => (s.rootVer r).bind s.valueOf) (beq_iff_eq.1 hlen)
      obtain ⟨t, ins, _, hrv, hjn, _⟩ := h.made (r, ver) hr
      have hproj : st.projectionOf r = none :=
        h.plain hg (k := (r, .value)) fun i s hs => by
          obtain ⟨e, he, _⟩ := hends i s hs
          exact ⟨e, he⟩
      obtain ⟨n, hn, hnm, hnk⟩ := readInto_node (p := []) (ty' := t) h.wf hle ((hg.rootVer r).trans hrv) hproj
        (hg.nodes _ hjn) rfl (fun x hx => by cases hx) (unused_new st _)
      refine hrec.add (grown_readInto _ _ _ _).nodes h.wf hle.nodes hD ⟨⟨ver, hr⟩, ⟨n.ty, ?_⟩, rfl, hends⟩
      rw [← node_eta hnm hnk]
      exact hn
    · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h
  · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h

theorem lengthPlace_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J : State σ} (h : Around j fork rem roots T J) {acc : JoinPlaced σ}
    (hg : Grown T acc.1) {r ver : String} (hr : (r, ver) ∈ roots)
    {D : Key → Prop} (hD : ¬ D (r, .length)) (hrec : Recorded j fork rem roots acc.1 acc.2.1 D)
    (hle : Below (lengthPlace j fork rem r acc).1 J) :
    Recorded j fork rem roots (lengthPlace j fork rem r acc).1
      (lengthPlace j fork rem r acc).2.1 fun k => D k ∨ k = (r, .length) := by
  obtain ⟨st, bs, barred⟩ := acc
  have hg : Grown T st := hg
  have hrec : Recorded j fork rem roots st bs D := hrec
  unfold lengthPlace lengthEnds joinedVer at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hany
    rw [ite_eq_left hany] at hle
    split
    · rename_i hlen
      rw [ite_eq_left hlen] at hle
      dsimp only at hle ⊢
      have hends := ends_of h.unique (fun s => (s.rootVer r).bind s.extentOf?) (beq_iff_eq.1 hlen)
      obtain ⟨t, ins, _, hrv, hjn, _⟩ := h.made (r, ver) hr
      have hproj : st.projectionOf r = none :=
        h.plain hg (k := (r, .length)) fun i s hs => by
          obtain ⟨e, he, _⟩ := hends i s hs
          exact ⟨e, he⟩
      have hle1 := (grown_addValue (st.readInto (st.unused (j ++ " " ++ r ++ " value")) r [])
        ((st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).unused
          (st.unused (j ++ " " ++ r ++ " value") ++ ".len"))
        (.extent ((st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).canon
          (st.unused (j ++ " " ++ r ++ " value")))) (σ.int 64 false)).below hle
      obtain ⟨n, hn, hnm, hnk⟩ := readInto_node (p := []) (ty' := t) h.wf hle1 ((hg.rootVer r).trans hrv) hproj
        (hg.nodes _ hjn) rfl (fun x hx => by cases hx) (unused_new st _)
      obtain ⟨hv1, hv2⟩ := addValue_new
        (unused_new (st.readInto (st.unused (j ++ " " ++ r ++ " value")) r [])
          (st.unused (j ++ " " ++ r ++ " value") ++ ".len"))
        (.extent ((st.readInto (st.unused (j ++ " " ++ r ++ " value")) r []).canon
          (st.unused (j ++ " " ++ r ++ " value")))) (σ.int 64 false)
      refine hrec.add ((grown_readInto _ _ _ _).trans (grown_addValue _ _ _ _)).nodes h.wf hle.nodes hD
        ⟨⟨ver, hr⟩, ⟨n.name, n.ty, ?_, ?_⟩, rfl, hends⟩
      · rw [← node_eta rfl hnk]
        exact (grown_addValue _ _ _ _).nodes n hn
      · dsimp only
        rw [hv2, hnm]
        exact hv1
    · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h
  · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h

theorem measurePlace_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J st : State σ} (h : Around j fork rem roots T J) (hg : Grown T st)
    {r ver : String} (hr : (r, ver) ∈ roots) {bs : List Bounded} (barred : List String)
    {p : SPath} {m : String} (hpm : ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ (p, m) ∈ s.measuresOfVer u)
    (laws : StateLaws σ)
    {D : Key → Prop} (hD : ¬ D (r, .measure p m)) (hrec : Recorded j fork rem roots st bs D)
    (hle : Below (measurePlace j fork rem r (st, bs, barred) (p, m)).1 J) :
    Recorded j fork rem roots (measurePlace j fork rem r (st, bs, barred) (p, m)).1
      (measurePlace j fork rem r (st, bs, barred) (p, m)).2.1 fun k => D k ∨ k = (r, .measure p m) := by
  unfold measurePlace measureEnds joinedVer at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hlen
    rw [ite_eq_left hlen] at hle
    dsimp only at hle ⊢
    have hends := ends_of h.unique (fun s => (s.rootVer r).bind fun e => s.measureAt? e p m) (beq_iff_eq.1 hlen)
    obtain ⟨t, ins, _, hrv, hjn, htys⟩ := h.made (r, ver) hr
    have hproj : st.projectionOf r = none :=
      h.plain hg (k := (r, .measure p m)) fun i s hs => by
        obtain ⟨e, he, _⟩ := hends i s hs
        exact ⟨e, he⟩
    obtain ⟨i, s, u, hs, hu, hmem⟩ := hpm
    have hws := h.inputs i s hs
    have hsub : ∀ x ∈ p.subscripts, J.has x = true := by
      intro x hx
      rcases measuresOf_mem hmem with e | ⟨y, t', hy⟩
      · subst e
        cases hx
      · obtain ⟨k, hk, e⟩ := readsOlder_mem s.nodes (wf_parts hws).2.1 _ hy x (List.mem_cons_of_mem _ hx)
        rw [← e]
        exact has_of_mem (h.kept i s hs k hk)
    have hpt : ∃ t', pathTy σ t p = some t' := by
      rcases measuresOf_mem hmem with e | ⟨y, t', hy⟩
      · subst e
        exact ⟨t, rfl⟩
      · exact ⟨t', read_ty laws hws hy (htys i s hs u hu)⟩
    obtain ⟨t', hpt⟩ := hpt
    have hle1 := (grown_measureRead (st.readInto (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) r p)
      ((st.readInto (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) r p).unused
        (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value") ++ "." ++ m))
      (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")) m).below hle
    obtain ⟨n, hn, hnm, hnk⟩ := readInto_node h.wf hle1 ((hg.rootVer r).trans hrv) hproj
      (hg.nodes _ hjn) hpt hsub (unused_new st _)
    obtain ⟨hv1, hv2⟩ := measureRead_node (m := m) (n := n) (by rw [← hnm]; exact tyOf_below hle1 h.wf hn) hnm
      (unused_new _ (st.unused (j ++ " " ++ r ++ SPath.key p ++ " value") ++ "." ++ m))
    refine hrec.add ((grown_readInto _ _ _ _).trans (grown_measureRead _ _ _ _)).nodes h.wf hle.nodes hD
      ⟨⟨ver, hr⟩, ⟨n.name, n.ty, ?_, ?_⟩, rfl, hends⟩
    · rw [← node_eta rfl hnk]
      exact (grown_measureRead _ _ _ _).nodes n hn
    · dsimp only
      rw [hv2]
      exact hv1
  · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h

theorem measurePlaces_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J : State σ} (h : Around j fork rem roots T J) (laws : StateLaws σ)
    {r ver : String} (hr : (r, ver) ∈ roots) :
    ∀ (ms : List (SPath × String)) (acc : JoinPlaced σ) (D : Key → Prop), ms.Nodup →
      (∀ x ∈ ms, ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ x ∈ s.measuresOfVer u) →
      (∀ x ∈ ms, ¬ D (r, .measure x.1 x.2)) → Grown T acc.1 → Recorded j fork rem roots acc.1 acc.2.1 D →
      Below (ms.foldl (measurePlace j fork rem r) acc).1 J →
      Recorded j fork rem roots (ms.foldl (measurePlace j fork rem r) acc).1
        (ms.foldl (measurePlace j fork rem r) acc).2.1 fun k => D k ∨ k.1 = r
  | [], acc, D, _, _, _, _, hrec, _ => hrec.weaken (fun _ h => h) fun _ h => Or.inl h
  | (p, m) :: ms, (st, bs, barred), D, hn, hms, hD, hg, hrec, hle => by
    rw [List.foldl_cons] at hle ⊢
    obtain ⟨hx, hn'⟩ := List.nodup_cons.1 hn
    have hle1 := (grown_placed (grown_measurePlace j fork rem r) ms
      (measurePlace j fork rem r (st, bs, barred) (p, m))).below hle
    have h1 := measurePlace_recorded h hg hr barred (hms (p, m) List.mem_cons_self) laws
      (hD (p, m) List.mem_cons_self) hrec hle1
    have h2 := measurePlaces_recorded h laws hr ms (measurePlace j fork rem r (st, bs, barred) (p, m)) _ hn'
      (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (by
        intro x hx' hd
        rcases hd with hd | hd
        · exact hD x (List.mem_cons_of_mem _ hx') hd
        · simp only [Prod.mk.injEq, PlacePart.measure.injEq, true_and] at hd
          exact hx ((Prod.ext hd.1 hd.2 : x = (p, m)) ▸ hx'))
      (hg.trans (grown_measurePlace j fork rem r (st, bs, barred) (p, m))) h1 hle
    refine h2.weaken (fun _ h => h) fun k hk => ?_
    rcases hk with (hk | hk) | hk
    · exact Or.inl hk
    · exact Or.inr (by rw [hk])
    · exact Or.inr hk

theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_erase n _ ?_⟩
    · rw [List.mem_eraseDups, List.mem_filter] at hm
      simp at hm
    · have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h
      omega

theorem measuredPlaces_mem {rem : List (Nat × State σ)} {r : String} {ty : σ.Ty} {x : SPath × String}
    (h : x ∈ measuredPlaces rem r ty) :
    ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ x ∈ s.measuresOfVer u := by
  unfold measuredPlaces at h
  rw [List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at h
  obtain ⟨⟨⟨i, s⟩, hs, hx⟩, _⟩ := h
  dsimp only at hx
  cases hu : s.rootVer r with
  | none => rw [hu] at hx; cases hx
  | some u =>
    rw [hu] at hx
    exact ⟨i, s, u, hs, hu, hx⟩

theorem places_fold {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J : State σ} (h : Around j fork rem roots T J) (laws : StateLaws σ) :
    ∀ (l : List (String × String)) (acc : JoinPlaced σ) (D : Key → Prop), (l.map (·.1)).Nodup →
      (∀ x ∈ l, x ∈ roots) → (∀ x ∈ l, ∀ k : Key, k.1 = x.1 → ¬ D k) → Grown T acc.1 →
      Recorded j fork rem roots acc.1 acc.2.1 D → Below (l.foldl (joinPlace j fork rem) acc).1 J →
      ∃ D', Recorded j fork rem roots (l.foldl (joinPlace j fork rem) acc).1
        (l.foldl (joinPlace j fork rem) acc).2.1 D'
  | [], _, D, _, _, _, _, hrec, _ => ⟨D, hrec⟩
  | (r, ver) :: l, (st, bs, barred), D, hn, hl, hD, hg, hrec, hle => by
    rw [List.foldl_cons] at hle ⊢
    rw [List.map_cons, List.nodup_cons] at hn
    have hr := hl (r, ver) List.mem_cons_self
    have hle1 := (grown_placed (grown_joinPlace j fork rem) l
      (joinPlace j fork rem (st, bs, barred) (r, ver))).below hle
    have hstep : Recorded j fork rem roots (joinPlace j fork rem (st, bs, barred) (r, ver)).1
        (joinPlace j fork rem (st, bs, barred) (r, ver)).2.1 fun k => D k ∨ k.1 = r := by
      unfold joinPlace at hle1 ⊢
      dsimp only at hle1 ⊢
      cases ht : st.tyOf ver with
      | none => exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h
      | some ty =>
        rw [ht] at hle1
        dsimp only at hle1 ⊢
        have hle2 := (grown_placed (grown_measurePlace j fork rem r) (measuredPlaces rem r ty)
          (lengthPlace j fork rem r (bindingPlace j fork rem (st, bs, barred) r ty))).below hle1
        have hle3 := (grown_lengthPlace j fork rem r (bindingPlace j fork rem (st, bs, barred) r ty)).below hle2
        have hg1 := hg.trans (grown_bindingPlace j fork rem r ty st bs barred)
        have h0 := bindingPlace_recorded h hg hr ty barred (hD (r, ver) List.mem_cons_self (r, .value) rfl) hrec hle3
        have h1 := lengthPlace_recorded h (acc := bindingPlace j fork rem (st, bs, barred) r ty) hg1 hr (by
          intro hd
          rcases hd with hd | hd
          · exact hD (r, ver) List.mem_cons_self (r, .length) rfl hd
          · simp at hd) h0 hle2
        have h2 := measurePlaces_recorded h laws hr (measuredPlaces rem r ty)
          (lengthPlace j fork rem r (bindingPlace j fork rem (st, bs, barred) r ty)) _
          (nodup_erase _ _ (Nat.le_refl _)) (fun x hx => measuredPlaces_mem hx) (by
            intro x _ hd
            rcases hd with (hd | hd) | hd
            · exact hD (r, ver) List.mem_cons_self (r, .measure x.1 x.2) rfl hd
            · simp at hd
            · simp at hd)
          (hg1.trans (grown_lengthPlace j fork rem r _)) h1 hle1
        refine h2.weaken (fun _ h => h) fun k hk => ?_
        rcases hk with ((hk | hk) | hk) | hk
        · exact Or.inl hk
        · exact Or.inr (by rw [hk])
        · exact Or.inr (by rw [hk])
        · exact Or.inr hk
    refine places_fold h laws l _ _ hn.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx k hk hd => ?_)
      (hg.trans (grown_joinPlace j fork rem (st, bs, barred) (r, ver))) hstep hle
    rcases hd with hd | hd
    · exact hD x (List.mem_cons_of_mem _ hx) k hk hd
    · exact hn.1 (List.mem_map.2 ⟨x, hx, hk.symm.trans hd⟩)

end Bounds
end StateProof
end Kernel
