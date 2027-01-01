module

public import Whitefoot.ObligationProblem.ClauseProof

/-!
# A part that versions leave as it was is one value

`leftOrigin` finds, from the definitions of a problem's versions, the oldest
version that holds a part of a version. Each definition holds of the versions'
contents (`Base.passes`), a joined one that some input passes its content
(`Base.vers_one`), so the part is the same in both (`leftOrigin_mem`), and what
the problem states of the two reads holds (`Base.left_holds`). So a clause whose
reads are taken at those versions holds where the clause does
(`originSchema_holds`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

/-! ## What a definition passes on -/

/-- What following a part needs of a version's definition: what the definition
says, and of a joined one that some version it names has its content. -/
def Passes (J : Interp) (d : Nat × Der.VerDef) : Prop :=
  match d.2 with
  | .joined _ vs => vs ≠ [] → ∃ u, some u ∈ vs ∧ ∀ q, J.mem d.1 q = J.mem u q
  | e => Der.VerDef.holds J d.1 [] e

theorem partsFrom_spec (J : Interp) : ∀ {place q : List Der.Step}, partsFrom place q = true →
    Der.isPrefix (place.map (Der.Step.val J.val)) (q.map (Der.Step.val J.val)) = false ∧
      Der.isPrefix (q.map (Der.Step.val J.val)) (place.map (Der.Step.val J.val)) = false
  | [], _, h => by simp [partsFrom] at h
  | .sel _ :: _, [], h => by simp [partsFrom] at h
  | .sub _ :: _, [], h => by simp [partsFrom] at h
  | .sel a :: place, .sel b :: q, h => by
    simp only [partsFrom] at h
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := partsFrom_spec J h
      simp only [List.map_cons, Der.isPrefix, h1, h2, Bool.and_false, and_self]
    · have n1 : (PathVal.sel a == PathVal.sel b) = false :=
        beq_eq_false_iff_ne.2 fun e => hab (PathVal.sel.inj e)
      have n2 : (PathVal.sel b == PathVal.sel a) = false :=
        beq_eq_false_iff_ne.2 fun e => hab (PathVal.sel.inj e).symm
      simp only [List.map_cons, Der.Step.val, Der.isPrefix, n1, n2, Bool.false_and, and_self]
  | .sub e :: place, .sub e' :: q, h => by
    simp only [partsFrom] at h
    obtain ⟨h1, h2⟩ := partsFrom_spec J h
    simp only [List.map_cons, Der.isPrefix, h1, h2, Bool.and_false, and_self]
  | .sel a :: place, .sub e :: q, _ => by
    have n1 : (PathVal.sel a == PathVal.sub (e.eval J.val)) = false := beq_eq_false_iff_ne.2 fun h => by cases h
    have n2 : (PathVal.sub (e.eval J.val) == PathVal.sel a) = false := beq_eq_false_iff_ne.2 fun h => by cases h
    simp only [List.map_cons, Der.Step.val, Der.isPrefix, n1, n2, Bool.false_and, and_self]
  | .sub e :: place, .sel a :: q, _ => by
    have n1 : (PathVal.sel a == PathVal.sub (e.eval J.val)) = false := beq_eq_false_iff_ne.2 fun h => by cases h
    have n2 : (PathVal.sub (e.eval J.val) == PathVal.sel a) = false := beq_eq_false_iff_ne.2 fun h => by cases h
    simp only [List.map_cons, Der.Step.val, Der.isPrefix, n1, n2, Bool.false_and, and_self]

theorem shapes_val (J : Interp) (q : List Der.Step) :
    (q.map (Der.Step.val J.val)).map PathVal.shape = q.map Der.Step.shape := by
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  cases s <;> rfl

/-- Whether each version has, along a path, the integer of the one the list
gives for it. -/
def SeenRight (J : Interp) (m : List (Nat × Nat)) (q : List PathVal) : Prop :=
  ∀ v, J.mem v q = J.mem (seenAs m v) q

theorem leftBy_mem {J : Interp} {m : List (Nat × Nat)} {q : List Der.Step}
    (hm : SeenRight J m (q.map (Der.Step.val J.val))) {self u : Nat} {e : Der.VerDef} (hp : Passes J (self, e))
    (h : leftBy q m e = some u) :
    J.mem self (q.map (Der.Step.val J.val)) = J.mem u (q.map (Der.Step.val J.val)) := by
  cases e with
  | write old place w =>
    have hd : Der.VerDef.holds J self [] (.write old place w) := hp
    simp only [leftBy] at h
    split at h
    · next hc =>
      cases h
      obtain ⟨h1, h2⟩ := partsFrom_spec J hc
      exact ((hd _).1 h1 h2).trans (hm old)
    · cases h
  | joined j vs =>
    cases vs with
    | nil => cases h
    | cons x vs =>
      cases x with
      | none => cases h
      | some w =>
        have hd : some w :: vs ≠ [] → ∃ u, some u ∈ some w :: vs ∧ ∀ q, J.mem self q = J.mem u q := hp
        simp only [leftBy] at h
        split at h
        · next hc =>
          cases h
          obtain ⟨u, hu, he⟩ := hd (List.cons_ne_nil _ _)
          rcases List.mem_cons.1 hu with hu | hu
          · cases hu
            exact (he _).trans (hm _)
          · have h1 := List.all_eq_true.1 hc _ hu
            have h2 : seenAs m u = seenAs m w := by simpa using h1
            exact (he _).trans ((hm u).trans (by rw [h2]))
        · cases h
  | kept old changed put =>
    have hd : Der.VerDef.holds J self [] (.kept old changed put) := hp
    simp only [leftBy] at h
    split at h
    · cases h
    · next hc =>
      cases h
      rcases hd (q.map (Der.Step.val J.val)) with h1 | ⟨c, hin, ht, _⟩
      · exact (h1 _ (.inl rfl)).trans (hm old)
      · have h2 := (Bool.and_eq_true_iff.1 ht).1
        rw [shapes_val] at h2
        exact absurd (List.any_eq_true.2 ⟨c, hin, h2⟩) hc

theorem leftAs_right {J : Interp} (q : List Der.Step) : ∀ {defs : List (Nat × Der.VerDef)},
    (∀ d ∈ defs, Passes J d) → SeenRight J (leftAs defs q) (q.map (Der.Step.val J.val))
  | [], _ => fun _ => rfl
  | d :: defs, hp => by
    have ih := leftAs_right q fun e he => hp e (List.mem_cons_of_mem _ he)
    have hcons : leftAs (d :: defs) q = match leftBy q (leftAs defs q) d.2 with
        | some u => (d.1, u) :: leftAs defs q
        | none => leftAs defs q := rfl
    rw [hcons]
    cases hb : leftBy q (leftAs defs q) d.2 with
    | none => exact ih
    | some u =>
      intro v
      by_cases hv : v = d.1
      · have hl : List.lookup v ((d.1, u) :: leftAs defs q) = some u := by simp [List.lookup, hv]
        show J.mem v _ = J.mem ((List.lookup v ((d.1, u) :: leftAs defs q)).getD v) _
        rw [hl, hv]
        exact leftBy_mem ih (hp d List.mem_cons_self) hb
      · have hne : (v == d.1) = false := beq_eq_false_iff_ne.2 hv
        have hl : List.lookup v ((d.1, u) :: leftAs defs q) = List.lookup v (leftAs defs q) := by
          simp [List.lookup, hne]
        show J.mem v _ = J.mem ((List.lookup v ((d.1, u) :: leftAs defs q)).getD v) _
        rw [hl]
        exact ih v

/-- The integer a version holds along a path. -/
def partOf (J : Interp) (r : Nat × List Der.Step) : Int := J.mem r.1 (r.2.map (Der.Step.val J.val))

/-- The part of a version is the one `leftOrigin` finds. -/
theorem leftOrigin_mem {J : Interp} {defs : List (Nat × Der.VerDef)} (hp : ∀ d ∈ defs, Passes J d) :
    ∀ (n v : Nat) (q : List Der.Step), partOf J (v, q) = partOf J (leftOrigin defs n v q)
  | 0, _, _ => rfl
  | n + 1, v, q => by
    have h0 : partOf J (v, q) = partOf J (seenAs (leftAs defs q) v, q) := leftAs_right q hp v
    unfold leftOrigin
    split
    · next x old w p hf =>
      have hk : x = seenAs (leftAs defs q) v := by simpa using List.find?_some hf
      have hd : Der.VerDef.holds J x [] (.write old [] (.read w p)) := hp _ (List.mem_of_find?_eq_some hf)
      have h1 : J.mem x (q.map (Der.Step.val J.val)) =
          J.mem w (p.map (Der.Step.val J.val) ++ q.map (Der.Step.val J.val)) :=
        (hd (q.map (Der.Step.val J.val))).2.2 w p (q.map (Der.Step.val J.val)) rfl rfl
      have h2 : partOf J (seenAs (leftAs defs q) v, q) = partOf J (w, p ++ q) := by
        rw [← hk]
        exact h1.trans (congrArg (J.mem w) List.map_append.symm)
      exact (h0.trans h2).trans (leftOrigin_mem hp n w (p ++ q))
    · exact h0

theorem leftPairs_mem {J : Interp} {defs plain : List (Nat × Der.VerDef)} (hp : ∀ d ∈ defs, Passes J d) {v : Nat}
    {q : List Der.Step} {e : (Nat × List Der.Step) × (Nat × List Der.Step)} (h : e ∈ leftPairs defs plain v q) :
    partOf J e.1 = partOf J e.2 := by
  unfold leftPairs at h
  obtain ⟨y, _, h⟩ := List.mem_filterMap.1 h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact leftOrigin_mem hp defs.length y.1 y.2

/-! ## The definitions of a state's versions -/

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

/-- A joined version holds what one of its inputs does. -/
theorem Base.joined_one (B : Base E v entry now hist) {name j : String} {ins : List String} {ty : σ.Ty}
    (hn : (⟨name, .ver (.joined j ins), ty⟩ : SNode σ) ∈ E.st.nodes) (hne : ins ≠ [])
    (ht : (ins.all fun y => (E.st.tyOf y).any (σ.sameTy ty)) = true) :
    ∃ y ∈ ins, ∀ q, E.mem v (evalAll σ v E.st) name q = E.mem v (evalAll σ v E.st) y q := by
  cases hb : (v.took j).bind (ins[·]?) with
  | some y =>
    obtain ⟨i, h1, h2⟩ := rel_bind_some hb
    have hy := List.mem_of_getElem? h2
    exact ⟨y, hy, B.joined_mem hn h1 h2 (List.all_eq_true.1 ht y hy)⟩
  | none =>
    obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨y, List.mem_cons_self, fun q => ?_⟩
    cases hv : contentValue (evalAll σ v E.st) name with
    | none =>
      refine (congrFun (B.mem_fallback hn hv) q).trans ?_
      simp only [fallback, Env.copyOf, Option.filter_none, hb]
    | some w =>
      exfalso
      have h1 : nodeContent σ v (evalAll σ v E.st) E.st.tyOf ⟨name, .ver (.joined j (y :: rest)), ty⟩ =
          some (.owned w) := (Growing.node_content B.wf v hn).symm.trans (Growing.contentValue_some hv)
      simp only [nodeContent] at h1
      cases htook : v.took j with
      | none =>
        rw [htook] at h1
        exact nomatch (show (none : Option Held) = some (.owned w) from h1)
      | some i =>
        rw [htook] at h1 hb
        have hb' : (y :: rest)[i]? = none := hb
        dsimp only at h1
        rw [hb'] at h1
        exact nomatch (show (none : Option Held) = some (.owned w) from h1)

theorem fieldsTr_writes {x : String} : ∀ (fields : List (SStep × String)) (k : Nat) {ds : List (Nat × Der.VerDef)},
    fieldsTr E x k fields = .ok ds → ∀ {self a : Nat} {vs : List (Option Nat)}, (self, Der.VerDef.joined a vs) ∈ ds → False
  | [], _, _, h, _, _, _, hd => by
    unfold fieldsTr at h
    cases h
    cases hd
  | (s, y) :: rest, k, _, h, _, _, _, hd => by
    unfold fieldsTr at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨ds', hds, h⟩ := bind_ok h
    cases pure_ok h
    rcases List.mem_cons.1 hd with hd | hd
    · cases hd
    · exact fieldsTr_writes rest (k + 1) hds hd

/-- Some version a joined version's definition names has its content. -/
theorem Base.vers_one (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {ds : List (Nat × Der.VerDef)}
    (h : verTr E n = .ok ds) {self a : Nat} {vs : List (Option Nat)} (hd : (self, Der.VerDef.joined a vs) ∈ ds)
    (hne : vs ≠ []) : ∃ u, some u ∈ vs ∧ ∀ q, J.mem self q = J.mem u q := by
  have hh : Der.VerDef.holds J self [{ id := a, sel := a, cases := [] }] (.joined a vs) :=
    B.vers_hold hJ (fun jn hj => by cases List.mem_singleton.1 hj; rfl) hn h _ hd
  -- the number of the case taken gives the version
  have pick : ∀ (us : List Nat) (i : Nat), vs = us.map some → J.val a = (i : Int) → i < us.length →
      ∃ u, some u ∈ vs ∧ ∀ q, J.mem self q = J.mem u q := by
    intro us i he hv hi
    subst he
    exact ⟨us[i], List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩,
      hh _ (List.mem_singleton.2 rfl) rfl i us[i] hv (by simp [List.getElem?_eq_getElem hi])⟩
  clear hh
  unfold verTr at h
  obtain ⟨sf, hself, h'⟩ := bind_ok h
  clear h
  have h := h'
  clear h'
  cases hc : E.copyOf n with
  | some c =>
    rw [hc] at h
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases pure_ok h
    cases List.mem_singleton.1 hd
  | none =>
    rw [hc] at h
    obtain ⟨name, kind, ty⟩ := n
    dsimp only at h hself
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases pure_ok h
        cases List.mem_singleton.1 hd
      · cases pure_ok h
        cases hd
    · next tag fields =>
      split at h
      · exact (fieldsTr_writes fields 0 h hd).elim
      · cases h
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        cases pure_ok h
        cases List.mem_singleton.1 hd
      · cases h
    · next j ins =>
      split at h
      · next ht =>
        obtain ⟨b, hb, h⟩ := bind_ok h
        obtain ⟨ws, hws, h⟩ := bind_ok h
        cases pure_ok h
        clear pick
        cases List.mem_singleton.1 hd
        have hlen := (tr_mapM_at hws).1
        have hins : ins ≠ [] := by
          intro he
          rw [he] at hlen
          exact hne (by simp [List.length_eq_zero_iff.1 hlen])
        obtain ⟨y, hy, hq⟩ := B.joined_one hn hins ht
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
        have hlt : i < ws.length := by
          rw [hlen]
          exact (List.getElem?_eq_some_iff.1 hi).1
        obtain ⟨x, h1, h2⟩ := (tr_mapM_at hws).2 (List.getElem?_eq_getElem hlt)
        rw [hi] at h1
        cases h1
        refine ⟨ws[i], List.mem_map.2 ⟨_, List.getElem_mem hlt, rfl⟩, fun q => ?_⟩
        rw [ver_mem hJ hself, ver_mem hJ h2]
        exact hq q
      · cases h
    · next c choice chosen other =>
      split at h
      · next ht =>
        rw [Bool.and_eq_true] at ht
        obtain ⟨b, hb, h⟩ := bind_ok h
        obtain ⟨os, hos, h⟩ := bind_ok h
        have hcases : E.selectCases name ≠ [] := by
          intro he
          rw [he] at ht
          simp at ht
        obtain ⟨c', h2, _⟩ := B.select_case hcases
        have hlt := (List.getElem?_eq_some_iff.1 h2).1
        have hval : J.val b = (E.selectVal v (evalAll σ v E.st) name : Int) := B.key_val hJ hb
        have hlen : os.length = (E.selectCases name).tail.length := by
          unfold Env.kept at hos
          exact (tr_mapM_at hos).1
        have hl : ∀ x : Nat, E.selectVal v (evalAll σ v E.st) name < (x :: os).length := by
          intro x
          rw [List.length_cons, hlen, List.length_tail]
          omega
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨new, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          cases pure_ok h
          rcases List.mem_cons.1 hd with hd | hd
          · cases hd
            exact pick (new :: os) _ rfl hval (hl new)
          · cases List.mem_singleton.1 hd
        · split at h
          · obtain ⟨_, _, h⟩ := bind_ok h
            obtain ⟨new, _, h⟩ := bind_ok h
            obtain ⟨_, _, h⟩ := bind_ok h
            cases pure_ok h
            rcases List.mem_cons.1 hd with hd | hd
            · cases hd
              exact pick (new :: os) _ rfl hval (hl new)
            · cases List.mem_singleton.1 hd
          · obtain ⟨new, _, h⟩ := bind_ok h
            cases pure_ok h
            cases List.mem_singleton.1 hd
            exact pick (new :: os) _ rfl hval (hl new)
      · cases h
    · next reads selection =>
      split at h
      · cases pure_ok h
        cases hd
      · next hce =>
        obtain ⟨b, hb, h⟩ := bind_ok h
        obtain ⟨ds', hds, h⟩ := bind_ok h
        cases pure_ok h
        rcases List.mem_cons.1 hd with hd | hd
        · have hval : J.val b = (E.selectVal v (evalAll σ v E.st) name : Int) := B.key_val hJ hb
          cases hd
          obtain ⟨c', h2, _⟩ := B.select_case (x := name) fun he => hce (by simp [he])
          have hlt := (List.getElem?_eq_some_iff.1 h2).1
          have hs : (E.selectCases name).length = reads.length := by
            have hnode : E.st.node? name = some ⟨name, .val (.refRead reads selection), ty⟩ := node?_of_mem B.names hn
            cases hw : E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads &&
                reads.all fun r => E.names r.target.cond with
            | true => simp only [Env.selectCases, hnode, hw, ↓reduceIte, List.length_map]
            | false =>
              exact absurd (by
                simp only [Env.selectCases, hnode, hw, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]) hce
          have hlen : ds'.length = reads.length := by
            unfold altsTr at hds
            rw [(tr_mapM_at hds).1, List.length_zipIdx]
          refine pick (ds'.map (·.1)) _ (by simp [Function.comp_def]) hval ?_
          rw [List.length_map, hlen, ← hs]
          exact hlt
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
          obtain ⟨_, _, _, _, _, _, _, he⟩ := altsTr_at hds hi
          cases (show Der.VerDef.joined a vs = _ from he)
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        cases pure_ok h
        cases List.mem_singleton.1 hd
      · cases pure_ok h
        cases hd
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        cases pure_ok h
        cases List.mem_singleton.1 hd
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok h
          obtain ⟨_, _, h⟩ := bind_ok h
          cases pure_ok h
          cases List.mem_singleton.1 hd
        · split at h
          · obtain ⟨_, _, h⟩ := bind_ok h
            obtain ⟨_, _, h⟩ := bind_ok h
            obtain ⟨_, _, h⟩ := bind_ok h
            cases pure_ok h
            cases List.mem_singleton.1 hd
          · split at h
            · obtain ⟨_, _, h⟩ := bind_ok h
              obtain ⟨_, _, h⟩ := bind_ok h
              cases pure_ok h
              cases List.mem_singleton.1 hd
            · cases pure_ok h
              cases hd

theorem Base.passes (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {n : SNode σ} (hn : n ∈ E.st.nodes) {ds : List (Nat × Der.VerDef)}
    (h : verTr E n = .ok ds) : ∀ d ∈ ds, Passes J d := by
  rintro ⟨self, e⟩ hd
  have h1 : Der.VerDef.holds J self [] e := B.vers_hold hJ (fun _ hj => by cases hj) hn h _ hd
  cases e with
  | joined a vs => exact B.vers_one hJ hn h hd
  | write old place w => exact h1
  | kept old changed put => exact h1

/-- What the problem states of a part that versions left as it was holds. -/
theorem Base.left_holds (B : Base E v entry now hist) {f : RelFrame σ.toRelSetting} {J : Interp}
    (hJ : Below E f v (evalAll σ v E.st) J) {defs plain : List (Nat × Der.VerDef)} (hp : ∀ d ∈ defs, Passes J d)
    {k : Key} {ls : List Lit} (h : leftTr E defs plain k = .ok ls) : ∀ l ∈ ls, l.holds J := by
  cases k with
  | read x p =>
    intro l hl
    have read : ∀ {e : Nat × List Der.Step} {a : Der.Atom}, E.key (.read e.1 e.2) = .ok a →
        J.val a = partOf J e := by
      intro e a ha
      unfold partOf
      rw [hJ.mem]
      exact B.key_val hJ ha
    unfold leftTr at h
    obtain ⟨e, he, h1⟩ := tr_mapM_mem h hl
    obtain ⟨a, ha, h1⟩ := bind_ok h1
    obtain ⟨b, hb, h1⟩ := bind_ok h1
    cases pure_ok h1
    refine eq_holds ?_
    rw [Der.Affine.eval_var, Der.Affine.eval_var, read ha, read hb]
    exact leftPairs_mem hp he
  | _ =>
    intro l hl
    unfold leftTr at h
    cases h
    cases hl

/-- The reads of a clause have the same values at the versions `originSchema`
takes them of, whatever the reads before them are valued. -/
theorem originReads_vals {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {I : Interp}
    (hI : Below E f v M I) {defs : List (Nat × Der.VerDef)}
    (hp : ∀ J, Below E f v M J → ∀ d ∈ defs, Passes J d) {s : Der.Schema} {xs : List Int}
    (hv : ∀ w ∈ s.vars, localBase ≤ w.atom) : ∀ (rs : List Der.Read) (A : List (Der.Atom × Int)),
    (∀ r ∈ rs, localBase ≤ r.atom) → (∀ e ∈ A, localBase ≤ e.1) →
      (rs.map (originRead defs)).foldl (Der.Elaborate.rvStep s I xs) A = rs.foldl (Der.Elaborate.rvStep s I xs) A
  | [], _, _, _ => rfl
  | r :: rs, A, hr, hA => by
    have hJ : Below E f v M { I with val := Der.Elaborate.rvVal s I xs A } := by
      refine ⟨hI.mem, hI.dom, fun a ha => Eq.trans ?_ (hI.val a ha)⟩
      show Der.Elaborate.rvVal s I xs A a = I.val a
      rw [Der.Elaborate.rvVal_of_not_mem]
      · unfold Der.Schema.varVal
        cases h : (s.vars.zip xs).find? (fun p => p.1.atom == a) with
        | none => rfl
        | some p =>
          have h1 : p.1.atom = a := by simpa using List.find?_some h
          have h2 := hv p.1 (List.of_mem_zip (List.mem_of_find?_eq_some h)).1
          exact absurd (h1 ▸ h2) (Nat.not_le.2 ha)
      · intro hm
        obtain ⟨e, h1, h2⟩ := List.mem_map.1 hm
        exact absurd (h2 ▸ hA e h1) (Nat.not_le.2 ha)
    have hstep : Der.Elaborate.rvStep s I xs A (originRead defs r) = Der.Elaborate.rvStep s I xs A r :=
      congrArg (fun z => A ++ [(r.atom, z)]) (leftOrigin_mem (hp _ hJ) defs.length r.ver r.path).symm
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    refine originReads_vals hI hp hv rs _ (fun q hq => hr q (List.mem_cons_of_mem _ hq)) fun e he => ?_
    rcases List.mem_append.1 (show e ∈ A ++ [_] from he) with he | he
    · exact hA e he
    · cases List.mem_singleton.1 he
      exact hr r List.mem_cons_self

/-- A clause holds with its reads taken at older versions where it does with
them as they are. -/
theorem originSchema_holds {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {I : Interp}
    (hI : Below E f v M I) {defs : List (Nat × Der.VerDef)}
    (hp : ∀ J, Below E f v M J → ∀ d ∈ defs, Passes J d) (s : Der.Schema) :
    (originSchema defs s).holds I ↔ s.holds I := by
  unfold originSchema
  split
  · next hc =>
    rw [Bool.and_eq_true] at hc
    have ht : ∀ xs, ({ s with reads := s.reads.map (originRead defs) } : Der.Schema).atTuple I xs = s.atTuple I xs := by
      intro xs
      have h : ({ s with reads := s.reads.map (originRead defs) } : Der.Schema).readVals I xs = s.readVals I xs :=
        originReads_vals hI hp (xs := xs) (fun w hw => of_decide_eq_true (List.all_eq_true.1 hc.1 w hw)) s.reads []
          (fun r hr => of_decide_eq_true (List.all_eq_true.1 hc.2 r hr)) fun e he => by cases he
      unfold Der.Schema.atTuple
      rw [h]
      rfl
    unfold Der.Schema.holds Der.Schema.holdsAt
    simp only [ht]
  · exact Iff.rfl

/-- The equality of a part and the one it is in an older version holds for each
value of the variables its path names. -/
theorem leftSchema_holds {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {I : Interp}
    (hI : Below E f v M I) {defs plain : List (Nat × Der.VerDef)}
    (hp : ∀ J, Below E f v M J → ∀ d ∈ defs, Passes J d) {r : Der.Read}
    {e : (Nat × List Der.Step) × (Nat × List Der.Step)} (he : e ∈ leftPairs defs plain r.ver r.path)
    (hord : readsOrdered (leftSchema r e) = true)
    (hnd : ((leftSchema r e).vars.map (·.atom) ++ (leftSchema r e).reads.map (·.atom)).Nodup) :
    (leftSchema r e).holds I := by
  intro _ xs _ _ _ cl hcl _
  have hr : ∀ q ∈ (leftSchema r e).reads, localBase ≤ q.atom := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_add_right _ _
    · rw [List.mem_singleton.1 hq]
      exact Nat.le_add_right _ _
  have hv : ∀ w ∈ (leftSchema r e).vars, localBase ≤ w.atom := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact of_decide_eq_true (List.mem_filter.1 (Der.Elaborate.mem_dedup ha)).2
  have hJ := below_tuple (xs := xs) hI hv hr
  have hread := atTuple_read (I := I) (xs := xs) hr hnd hord
  cases List.mem_singleton.1 hcl
  refine eq_holds ?_
  rw [Der.Affine.eval_var, Der.Affine.eval_var]
  exact (hread _ List.mem_cons_self).trans ((leftPairs_mem (hp _ hJ) he).trans
    (hread _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm)

/-- Each of `leftSchemas` holds. -/
theorem leftSchemas_hold {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)} {I : Interp}
    (hI : Below E f v M I) {defs : List (Nat × Der.VerDef)}
    (hp : ∀ J, Below E f v M J → ∀ d ∈ defs, Passes J d) {ss : List Der.Schema} {s : Der.Schema}
    (hs : s ∈ leftSchemas defs ss) (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) : s.holds I := by
  obtain ⟨hs, hord⟩ := List.mem_filter.1 hs
  obtain ⟨r, _, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
  exact leftSchema_holds hI hp he hord hnd

theorem originSchema_atoms (defs : List (Nat × Der.VerDef)) (s : Der.Schema) :
    (originSchema defs s).vars.map (·.atom) ++ (originSchema defs s).reads.map (·.atom) =
      s.vars.map (·.atom) ++ s.reads.map (·.atom) := by
  unfold originSchema
  split
  · rw [List.map_map]
    rfl
  · rfl

end Kernel.ObligationProblem
