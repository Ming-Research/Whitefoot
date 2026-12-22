import Whitefoot.StateProof.Bounds.Contents

/-!
# The places a join bounds, over its two folds (piece 7 of part L8's proofs)

`join_eq` writes a join as `joinBounds` over the two folds of its definition:
`vstep` gives each root whose version differs a joined version, and `pstep`
makes the joined value of each place those roots have. `join_places` is what
the bounds need of the result (`Placed`).
-/

namespace Kernel
namespace StateProof
namespace Bounds

variable {σ : StateSetting}

/-! ## The join, by its stages -/

def allOf (inputs : List (State σ)) : List (Nat × State σ) := inputs.zipIdx.map fun (st, i) => (i, st)

def remOf (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  (allOf inputs).filter fun (_, st) => !basisContradictory σ st

def liveOf (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  if (remOf σ inputs).isEmpty then allOf inputs else remOf σ inputs

def rootsOf (first : State σ) (live : List (Nat × State σ)) : List (String × String) :=
  first.roots.filter fun (p : String × String) => live.all fun (_, st) => st.roots.lookup p.1 |>.isSome

def joinedOf (first : State σ) (live : List (Nat × State σ)) : List (String × String) :=
  (rootsOf first live).filter fun (r, ver) => !(live.all fun (_, st) => st.rootVer r == some ver)

def baseOf (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ)
    (live : List (Nat × State σ)) : State σ :=
  let commonFact := fun (f : Fact) => live.all fun (_, st) => st.facts.any (·.id == f.id)
  let commonJoin := fun (e : Cond × String × List Nat) => live.all fun (_, st) => st.joins.any (·.2.1 == e.2.1)
  { nodes := State.unionNodes fork inputs,
    roots := rootsOf first live,
    names := first.names.filter fun p => live.all fun (_, st) => st.names.contains p,
    aliases := (live.flatMap fun (_, st) => st.aliases).eraseDups,
    facts := first.facts.filter commonFact ++
      live.flatMap fun (i, st) =>
        (st.facts.filter (!commonFact ·)).map fun f => { f with cond := { join := j, input := i } :: f.cond },
    joins := ([], j, (remOf σ inputs).map (·.1)) :: first.joins.filter commonJoin ++
      live.flatMap fun (i, st) =>
        (st.joins.filter (!commonJoin ·)).map fun (c, j', ins) => ({ join := j, input := i } :: c, j', ins),
    known := fork.known,
    carried := first.carried.filter fun c => (allOf inputs).all fun (_, st) => st.carried.any (·.id == c.id) }

def vstep (j : String) (inputs : List (State σ)) (st : State σ) (x : String × String) : State σ :=
  match x with
  | (r, ver) =>
    match st.tyOf ver with
    | some ty =>
      let jv := j ++ " " ++ r
      let vers := inputs.map fun s => (s.rootVer r).getD ver
      (st.addNode jv (.ver (.joined j vers)) ty).setRoot r jv
    | none => st

abbrev Acc (σ : StateSetting) := State σ × List Bounded × List String

def ostep (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String) (ty : σ.Ty)
    (st : State σ) (bs : List Bounded) (barred : List String) : Acc σ :=
  if σ.isInteger ty || σ.sameTy ty σ.truth then
    let x0 := (fork.rootVer r).bind fork.valueOf
    let ends := remaining.filterMap fun (i, s) =>
      ((s.rootVer r).bind s.valueOf).bind fun e => if s.readPlain e then some (i, e) else none
    if ends.length == remaining.length then
      let vName := st.unused (j ++ " " ++ r ++ " value")
      let st := st.readInto vName r []
      (st, bs ++ [({ x0, v := st.canon vName, ends } : Bounded)], barred)
    else (st, bs, barred ++ x0.toList)
  else (st, bs, barred)

def mstep (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : Acc σ) (x : SPath × String) : Acc σ :=
  match x with
  | (p, m) =>
    let atFork := fun (p : SPath) (m : String) => (fork.rootVer r).bind fun fv => fork.measureAt? fv p m
    let (st, bs, barred) := acc
    let endsM := remaining.filterMap fun (i, s) =>
      ((s.rootVer r).bind fun e => s.measureAt? e p m).bind fun y =>
        if s.readPlain y then some (i, y) else none
    if endsM.length == remaining.length then
      let rName := st.unused (j ++ " " ++ r ++ SPath.key p ++ " value")
      let st := st.readInto rName r p
      let vm := st.unused (rName ++ "." ++ m)
      let st := st.measureRead vm rName m
      (st, bs ++ [({ x0 := atFork p m, v := st.canon vm, ends := endsM } : Bounded)], barred)
    else (st, bs, barred ++ (atFork p m).toList)

def msOf (remaining : List (Nat × State σ)) (r : String) : List (SPath × String) :=
  (remaining.flatMap fun (_, s) => ((s.rootVer r).map s.measuresOfVer).getD []).eraseDups

def pstep (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (acc : Acc σ)
    (x : String × String) : Acc σ :=
  match x with
  | (r, ver) =>
    let (st, bs, barred) := acc
    match st.tyOf ver with
    | some ty => (msOf remaining r).foldl (mstep j fork remaining r) (ostep j fork remaining r ty st bs barred)
    | none => (st, bs, barred)

def versioned (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) :
    State σ :=
  (joinedOf first (liveOf σ inputs)).foldl (vstep j inputs) (baseOf σ j fork inputs first (liveOf σ inputs))

def placed (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) : Acc σ :=
  (joinedOf first (liveOf σ inputs)).foldl (pstep j fork (remOf σ inputs))
    (versioned σ j fork inputs first, [], [])

theorem join_eq {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat} {first : State σ}
    {rest : List (Nat × State σ)} (hl : liveOf σ inputs = (i, first) :: rest)
    (hne : (remOf σ inputs).isEmpty = false) :
    join σ j fork inputs = joinBounds σ j fork (remOf σ inputs) (placed σ j fork inputs first).2.1
      (placed σ j fork inputs first).2.2 (placed σ j fork inputs first).1 := by
  unfold Kernel.join
  dsimp only
  split
  · rename_i h
    have h' : liveOf σ inputs = [] := h
    rw [hl] at h'
    cases h'
  · rename_i i' first' rest' h
    have h' : liveOf σ inputs = (i', first') :: rest' := h
    rw [hl] at h'
    cases h'
    show (if (remOf σ inputs).isEmpty = true then (placed σ j fork inputs first).1
      else joinBounds σ j fork (remOf σ inputs) (placed σ j fork inputs first).2.1
        (placed σ j fork inputs first).2.2 (placed σ j fork inputs first).1) = _
    rw [hne]
    rfl

/-! ## The inputs the basis keeps -/

theorem allOf_mem {inputs : List (State σ)} {i : Nat} {s : State σ} (h : (i, s) ∈ allOf inputs) :
    inputs[i]? = some s := by
  obtain ⟨⟨s', k⟩, hz, he⟩ := List.mem_map.1 h
  dsimp only at he
  cases he
  exact List.mk_mem_zipIdx_iff_getElem?.1 hz

theorem mem_allOf {inputs : List (State σ)} {i : Nat} {s : State σ} (h : inputs[i]? = some s) :
    (i, s) ∈ allOf inputs :=
  List.mem_map.2 ⟨(s, i), List.mk_mem_zipIdx_iff_getElem?.2 h, rfl⟩

theorem remOf_mem {inputs : List (State σ)} {i : Nat} {s : State σ} (h : (i, s) ∈ remOf σ inputs) :
    inputs[i]? = some s ∧ basisContradictory σ s = false := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  exact ⟨allOf_mem h1, by simpa using h2⟩

theorem mem_remOf {inputs : List (State σ)} {i : Nat} {s : State σ} (h : inputs[i]? = some s)
    (hb : basisContradictory σ s = false) : (i, s) ∈ remOf σ inputs :=
  List.mem_filter.2 ⟨mem_allOf h, by simpa using hb⟩

theorem remOf_unique {inputs : List (State σ)} {i : Nat} {s s' : State σ} (h : (i, s) ∈ remOf σ inputs)
    (h' : (i, s') ∈ remOf σ inputs) : s' = s :=
  Option.some.inj ((remOf_mem h').1.symm.trans (remOf_mem h).1)

/-! ## The union of the inputs' nodes -/

theorem union_mem (fork : State σ) {n : SNode σ} : ∀ (inputs : List (State σ)) (acc : List (SNode σ)),
    n ∈ inputs.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc →
      n ∈ acc ∨ ∃ s ∈ inputs, n ∈ s.nodes
  | [], _, h => Or.inl h
  | s :: inputs, acc, h => by
    rcases union_mem fork inputs _ h with h | ⟨t, ht, hn⟩
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr ⟨s, List.mem_cons_self, (List.mem_filter.1 h).1⟩
      · exact Or.inl h
    · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hn⟩

theorem union_acc : ∀ (inputs : List (State σ)) (acc : List (SNode σ)) (n : SNode σ), n ∈ acc →
    n ∈ inputs.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc
  | [], _, _, h => h
  | _ :: inputs, _, n, h => union_acc inputs _ n (List.mem_append.2 (Or.inr h))

theorem union_has {s : State σ} {n : SNode σ} (hn : n ∈ s.nodes) :
    ∀ (inputs : List (State σ)) (acc : List (SNode σ)), s ∈ inputs →
      ∃ m ∈ inputs.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) acc,
        m.name = n.name
  | [], _, h => by cases h
  | t :: inputs, acc, h => by
    rcases List.mem_cons.1 h with rfl | h
    · cases ha : acc.any (·.name == n.name) with
      | true =>
        obtain ⟨m, hm, hmn⟩ := List.any_eq_true.1 ha
        exact ⟨m, union_acc inputs _ m (List.mem_append.2 (Or.inr hm)), by simpa using hmn⟩
      | false =>
        exact ⟨n, union_acc inputs _ n (List.mem_append.2 (Or.inl (List.mem_filter.2 ⟨hn, by simp [ha]⟩))), rfl⟩
    · exact union_has hn inputs _ h

/-! ## What the bounds leave of a state -/

theorem carry_fields (st : State σ) (id : String) (r : Rel) :
    (st.carry id r).nodes = st.nodes ∧ (st.carry id r).facts = st.facts := by
  unfold State.carry
  split <;> exact ⟨rfl, rfl⟩

theorem joinBounds_nodes (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (barred : List String) (st : State σ) :
    (joinBounds σ j fork inputs bs barred st).nodes = st.nodes := by
  unfold Kernel.joinBounds
  dsimp only
  rw [foldl_preserves State.nodes]
  intro st' a
  obtain ⟨⟨f, c, k⟩, n⟩ := a
  cases c <;> cases k <;> simp only [(carry_fields _ _ _).1, addFact_nodes]

theorem addFact_aliases' (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).aliases = st.aliases := addFact_aliases _ _ _ _ _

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
      simp [List.lookup_cons]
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
      Versions j inputs B T done → Versions j inputs B (l.foldl (vstep j inputs) T) (done ++ l)
  | [], done, T, _, _, h => by simpa using h
  | (r, ver) :: l, done, T, hn, hv, h => by
    have hvs := hv (r, ver) List.mem_cons_self
    have hrd : ∀ x ∈ done, x.1 ≠ r := by
      intro x hx e
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) r (List.mem_map.2 ⟨(r, ver), List.mem_cons_self, rfl⟩) e
    have hstep : Versions j inputs B (vstep j inputs T (r, ver)) (done ++ [(r, ver)]) := by
      unfold vstep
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
            · exact hrd x hx (jv_inj (e'.symm.trans e))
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
    have h2 := versions_fold hB l (done ++ [(r, ver)]) (vstep j inputs T (r, ver))
      (by simpa using hn) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hstep
    simpa using h2

/-! ## The places -/

/-- A place: its root, and for a measure of a part of it, the path to the
part and the measure. -/
abbrev Key := String × Option (SPath × String)

/-- The value a state names of a place, `none` where it names none. -/
def valueAt (s : State σ) : Key → Option String
  | (r, none) => (s.rootVer r).bind s.valueOf
  | (r, some (p, m)) => (s.rootVer r).bind fun e => s.measureAt? e p m

/-- The joined value a join gives a place, by its node in a state. -/
def JoinedAt (j : String) (T : State σ) : Key → String → Prop
  | (r, none), x => ∃ t, (⟨x, .val (.read (j ++ " " ++ r) []), t⟩ : SNode σ) ∈ T.nodes
  | (r, some (p, m)), x => ∃ y t, (⟨y, .val (.read (j ++ " " ++ r) p), t⟩ : SNode σ) ∈ T.nodes ∧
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
  obtain ⟨r, _ | ⟨p, m⟩⟩ := k
  · obtain ⟨t, h⟩ := h
    exact ⟨t, hg _ h⟩
  · obtain ⟨y, t, h1, h2⟩ := h
    exact ⟨y, t, hg _ h1, hg _ h2⟩

/-- Two places with one joined value are one place. -/
theorem JoinedAt.inj {j : String} {J : State σ} (hJ : J.WellFormed = true) {k k' : Key} {x : String}
    (h : JoinedAt j J k x) (h' : JoinedAt j J k' x) : k = k' := by
  obtain ⟨r, _ | ⟨p, m⟩⟩ := k <;> obtain ⟨r', _ | ⟨p', m'⟩⟩ := k'
  · obtain ⟨t, h⟩ := h
    obtain ⟨t', h'⟩ := h'
    have e := congrArg SNode.kind (node_unique hJ h h' rfl)
    simp only [NodeKind.val.injEq, SVal.read.injEq] at e
    rw [jv_inj e.1]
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
    simp only [NodeKind.val.injEq, SVal.measure.injEq] at e
    obtain ⟨ey, em⟩ := e
    subst ey
    subst em
    have e := congrArg SNode.kind (node_unique hJ h1 h1' rfl)
    simp only [NodeKind.val.injEq, SVal.read.injEq] at e
    rw [jv_inj e.1, e.2]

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

theorem filterMap_all {α β : Type} {g : α → Option β} {l : List α} (h : (l.filterMap g).length = l.length) :
    ∀ a ∈ l, (g a).isSome = true := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    have hle := filterMap_length_le g l
    cases hb : g b with
    | none =>
      simp only [List.filterMap_cons, hb, List.length_cons] at h
      omega
    | some c =>
      simp only [List.filterMap_cons, hb, List.length_cons] at h
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hb]
        rfl
      · exact ih (by omega) a ha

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

theorem grown_ostep (j : String) (fork : State σ) (rem : List (Nat × State σ)) (r : String) (ty : σ.Ty)
    (st : State σ) (bs : List Bounded) (barred : List String) :
    Grown st (ostep j fork rem r ty st bs barred).1 := by
  unfold ostep
  dsimp only
  split
  · split
    · exact grown_readInto _ _ _ _
    · exact Grown.refl _
  · exact Grown.refl _

theorem grown_mstep (j : String) (fork : State σ) (rem : List (Nat × State σ)) (r : String)
    (acc : Acc σ) (x : SPath × String) : Grown acc.1 (mstep j fork rem r acc x).1 := by
  obtain ⟨st, bs, barred⟩ := acc
  obtain ⟨p, m⟩ := x
  unfold mstep
  dsimp only
  split
  · exact (grown_readInto _ _ _ _).trans (grown_measureRead _ _ _ _)
  · exact Grown.refl _

theorem grown_acc {α : Type} {g : Acc σ → α → Acc σ} (hg : ∀ s a, Grown s.1 (g s a).1) :
    ∀ (l : List α) (s : Acc σ), Grown s.1 (l.foldl g s).1
  | [], s => Grown.refl s.1
  | a :: l, s => (hg s a).trans (grown_acc hg l (g s a))

theorem grown_pstep (j : String) (fork : State σ) (rem : List (Nat × State σ)) (acc : Acc σ)
    (x : String × String) : Grown acc.1 (pstep j fork rem acc x).1 := by
  obtain ⟨st, bs, barred⟩ := acc
  obtain ⟨r, ver⟩ := x
  unfold pstep
  dsimp only
  cases st.tyOf ver with
  | none => exact Grown.refl _
  | some ty => exact (grown_ostep j fork rem r ty st bs barred).trans (grown_acc (grown_mstep j fork rem r) _ _)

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

theorem ostep_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J st : State σ} (h : Around j fork rem roots T J) (hg : Grown T st)
    {r ver : String} (hr : (r, ver) ∈ roots) (ty : σ.Ty) {bs : List Bounded} (barred : List String)
    {D : Key → Prop} (hD : ¬ D (r, none)) (hrec : Recorded j fork rem roots st bs D)
    (hle : Below (ostep j fork rem r ty st bs barred).1 J) :
    Recorded j fork rem roots (ostep j fork rem r ty st bs barred).1 (ostep j fork rem r ty st bs barred).2.1
      fun k => D k ∨ k = (r, none) := by
  unfold ostep at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hty
    rw [if_pos hty] at hle
    split
    · rename_i hlen
      rw [if_pos hlen] at hle
      dsimp only at hle ⊢
      have hends := ends_of h.unique (fun s => (s.rootVer r).bind s.valueOf) (by simpa using hlen)
      obtain ⟨t, ins, _, hrv, hjn, _⟩ := h.made (r, ver) hr
      have hproj : st.projectionOf r = none :=
        h.plain hg (k := (r, none)) fun i s hs => by
          obtain ⟨e, he, _⟩ := hends i s hs
          exact ⟨e, he⟩
      obtain ⟨n, hn, hnm, hnk⟩ := readInto_node (p := []) (ty' := t) h.wf hle ((hg.rootVer r).trans hrv) hproj
        (hg.nodes _ hjn) rfl (fun x hx => by cases hx) (unused_new st _)
      refine hrec.add (grown_readInto _ _ _ _).nodes h.wf hle.nodes hD ⟨⟨ver, hr⟩, ⟨n.ty, ?_⟩, rfl, hends⟩
      rw [← node_eta hnm hnk]
      exact hn
    · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h
  · exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h

theorem mstep_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J st : State σ} (h : Around j fork rem roots T J) (hg : Grown T st)
    {r ver : String} (hr : (r, ver) ∈ roots) {bs : List Bounded} (barred : List String)
    {p : SPath} {m : String} (hpm : ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ (p, m) ∈ s.measuresOfVer u)
    (laws : StateLaws σ)
    {D : Key → Prop} (hD : ¬ D (r, some (p, m))) (hrec : Recorded j fork rem roots st bs D)
    (hle : Below (mstep j fork rem r (st, bs, barred) (p, m)).1 J) :
    Recorded j fork rem roots (mstep j fork rem r (st, bs, barred) (p, m)).1
      (mstep j fork rem r (st, bs, barred) (p, m)).2.1 fun k => D k ∨ k = (r, some (p, m)) := by
  unfold mstep at hle ⊢
  dsimp only at hle ⊢
  split
  · rename_i hlen
    rw [if_pos hlen] at hle
    dsimp only at hle ⊢
    have hends := ends_of h.unique (fun s => (s.rootVer r).bind fun e => s.measureAt? e p m) (by simpa using hlen)
    obtain ⟨t, ins, _, hrv, hjn, htys⟩ := h.made (r, ver) hr
    have hproj : st.projectionOf r = none :=
      h.plain hg (k := (r, some (p, m))) fun i s hs => by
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

theorem msteps_recorded {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J : State σ} (h : Around j fork rem roots T J) (laws : StateLaws σ)
    {r ver : String} (hr : (r, ver) ∈ roots) :
    ∀ (ms : List (SPath × String)) (acc : Acc σ) (D : Key → Prop), ms.Nodup →
      (∀ x ∈ ms, ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ x ∈ s.measuresOfVer u) →
      (∀ x ∈ ms, ¬ D (r, some x)) → Grown T acc.1 → Recorded j fork rem roots acc.1 acc.2.1 D →
      Below (ms.foldl (mstep j fork rem r) acc).1 J →
      Recorded j fork rem roots (ms.foldl (mstep j fork rem r) acc).1 (ms.foldl (mstep j fork rem r) acc).2.1
        fun k => D k ∨ k.1 = r
  | [], acc, D, _, _, _, _, hrec, _ => hrec.weaken (fun _ h => h) fun _ h => Or.inl h
  | (p, m) :: ms, (st, bs, barred), D, hn, hms, hD, hg, hrec, hle => by
    rw [List.foldl_cons] at hle ⊢
    obtain ⟨hx, hn'⟩ := List.nodup_cons.1 hn
    have hle1 := (grown_acc (grown_mstep j fork rem r) ms (mstep j fork rem r (st, bs, barred) (p, m))).below hle
    have h1 := mstep_recorded h hg hr barred (hms (p, m) List.mem_cons_self) laws
      (hD (p, m) List.mem_cons_self) hrec hle1
    have h2 := msteps_recorded h laws hr ms (mstep j fork rem r (st, bs, barred) (p, m)) _ hn'
      (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (by
        intro x hx' hd
        rcases hd with hd | hd
        · exact hD x (List.mem_cons_of_mem _ hx') hd
        · simp only [Prod.mk.injEq, Option.some.injEq, true_and] at hd
          exact hx (hd ▸ hx'))
      (hg.trans (grown_mstep j fork rem r (st, bs, barred) (p, m))) h1 hle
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

theorem msOf_mem {rem : List (Nat × State σ)} {r : String} {x : SPath × String} (h : x ∈ msOf rem r) :
    ∃ i s u, (i, s) ∈ rem ∧ s.rootVer r = some u ∧ x ∈ s.measuresOfVer u := by
  unfold msOf at h
  rw [List.mem_eraseDups, List.mem_flatMap] at h
  obtain ⟨⟨i, s⟩, hs, hx⟩ := h
  dsimp only at hx
  cases hu : s.rootVer r with
  | none => rw [hu] at hx; cases hx
  | some u =>
    rw [hu] at hx
    exact ⟨i, s, u, hs, hu, hx⟩

theorem places_fold {j : String} {fork : State σ} {rem : List (Nat × State σ)}
    {roots : List (String × String)} {T J : State σ} (h : Around j fork rem roots T J) (laws : StateLaws σ) :
    ∀ (l : List (String × String)) (acc : Acc σ) (D : Key → Prop), (l.map (·.1)).Nodup →
      (∀ x ∈ l, x ∈ roots) → (∀ x ∈ l, ∀ k : Key, k.1 = x.1 → ¬ D k) → Grown T acc.1 →
      Recorded j fork rem roots acc.1 acc.2.1 D → Below (l.foldl (pstep j fork rem) acc).1 J →
      ∃ D', Recorded j fork rem roots (l.foldl (pstep j fork rem) acc).1 (l.foldl (pstep j fork rem) acc).2.1 D'
  | [], _, D, _, _, _, _, hrec, _ => ⟨D, hrec⟩
  | (r, ver) :: l, (st, bs, barred), D, hn, hl, hD, hg, hrec, hle => by
    rw [List.foldl_cons] at hle ⊢
    rw [List.map_cons, List.nodup_cons] at hn
    have hr := hl (r, ver) List.mem_cons_self
    have hle1 := (grown_acc (grown_pstep j fork rem) l (pstep j fork rem (st, bs, barred) (r, ver))).below hle
    have hstep : Recorded j fork rem roots (pstep j fork rem (st, bs, barred) (r, ver)).1
        (pstep j fork rem (st, bs, barred) (r, ver)).2.1 fun k => D k ∨ k.1 = r := by
      unfold pstep at hle1 ⊢
      dsimp only at hle1 ⊢
      cases ht : st.tyOf ver with
      | none => exact hrec.weaken (fun _ h => h) fun _ h => Or.inl h
      | some ty =>
        rw [ht] at hle1
        dsimp only at hle1 ⊢
        have hle2 := (grown_acc (grown_mstep j fork rem r) (msOf rem r)
          (ostep j fork rem r ty st bs barred)).below hle1
        have h1 := ostep_recorded h hg hr ty barred (hD (r, ver) List.mem_cons_self (r, none) rfl) hrec hle2
        have h2 := msteps_recorded h laws hr (msOf rem r) (ostep j fork rem r ty st bs barred) _
          (nodup_erase _ _ (Nat.le_refl _)) (fun x hx => msOf_mem hx) (by
            intro x _ hd
            rcases hd with hd | hd
            · exact hD (r, ver) List.mem_cons_self (r, some x) rfl hd
            · simp at hd)
          (hg.trans (grown_ostep j fork rem r ty st bs barred)) h1 hle1
        refine h2.weaken (fun _ h => h) fun k hk => ?_
        rcases hk with (hk | hk) | hk
        · exact Or.inl hk
        · exact Or.inr (by rw [hk])
        · exact Or.inr hk
    refine places_fold h laws l _ _ hn.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (fun x hx k hk hd => ?_)
      (hg.trans (grown_pstep j fork rem (st, bs, barred) (r, ver))) hstep hle
    rcases hd with hd | hd
    · exact hD x (List.mem_cons_of_mem _ hx) k hk hd
    · exact hn.1 (List.mem_map.2 ⟨x, hx, hk.symm.trans hd⟩)

end Bounds
end StateProof
end Kernel
