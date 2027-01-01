module

public import Whitefoot.DescribeProof.ArgumentReads
public import Whitefoot.DescribeProof.Expressions.BindingKeys

/-! # Compare reference arguments at formation, including ordered runs -/

@[expose] public section

namespace Kernel.DescribeProof.ArgumentReplay

open StateProof _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {st : State σ} {v w : SValuation}
  {a a' : ArrivalAt σ} {act : Act σ}

private theorem same_ref {p : Place} {xs ys : List Place} {f : Held → Bool}
    (same : ((some (Held.ref p xs)).filter f).map Held.selectors =
      ((some (Held.ref p ys)).filter f).map Held.selectors) :
    (some (Held.ref p xs)).filter f = (some (Held.ref p ys)).filter f := by
  cases l : f (.ref p xs) <;> cases r : f (.ref p ys) <;>
    simp [Option.filter, l, r, Held.selectors] at same ⊢ <;> exact same

private theorem fits_eq (place : v.place = w.place) (t : RefTarget)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty) (h : Held) :
    t.fits σ v memo tyOf h = t.fits σ w memo tyOf h := by
  cases v
  cases w
  dsimp only at place
  cases place
  rfl

private theorem ref_eq (place : v.place = w.place) (took : v.took = w.took)
    (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (n : SNode σ) {ts : List RefTarget} (kind : n.kind = .val (.ref ts))
    (same : v.own n.name = w.own n.name ∨
      (evalNode σ v memo tyOf n).map Held.selectors = (evalNode σ w memo tyOf n).map Held.selectors ∧
      ∀ t ∈ ts, t.capture.isRun = false ∧ t.capture.isSaved = false) :
    evalNode σ v memo tyOf n = evalNode σ w memo tyOf n := by
  have sel : RefTarget.selected v memo = RefTarget.selected w memo := by
    funext t
    simp only [RefTarget.selected, SValuation.holds, took]
  simp only [evalNode, nodeContent, kind, sel] at same ⊢
  cases found : ts.find? (RefTarget.selected w memo) with
  | none => rfl
  | some t =>
    rcases same with own | plain
    · simp only [RefTarget.given, fits_eq place, own, place]
    · obtain ⟨keys, all⟩ := plain
      obtain ⟨run, saved⟩ := all t (List.mem_of_find?_eq_some found)
      simp only [found, RefTarget.given, run, saved, Bool.false_eq_true, ↓reduceIte, place] at keys ⊢
      cases other : (t.capture != .plain) with
      | true => rfl
      | false =>
        simp only [other, Bool.false_eq_true, ↓reduceIte] at keys ⊢
        cases proj : t.projection with
        | some => rfl
        | none =>
          cases hp : w.place t.root with
          | none => rfl
          | some p =>
            cases hy : contentValue memo t.ver with
            | none => rfl
            | some y =>
              cases ht : tyOf t.ver with
              | none => rfl
              | some ty =>
                dsimp only
                cases path : walkPath σ (contentIndex memo) y ty t.path with
                | none => rfl
                | some pair =>
                  simp only [proj, hp, hy, ht, path, Option.map_some] at keys
                  exact same_ref keys

private theorem ref_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : act.formedIn st = true) (x : String) (ts : List RefTarget)
    (nodes : ∀ n ∈ (st.perform act).nodes, ¬ Computed n.kind → n ∉ st.nodes →
      n.name = x ∧ n.kind = .val (.ref ts))
    (source : ∀ {a a' b b' : ArrivalAt σ} {v w : SValuation}, Agree st a a' v w →
      ActTaken σ st v a b act → ActTaken σ st w a' b' act →
      v.own x = w.own x ∨
        (contentIn (evalAll σ v (st.perform act)) x).map Held.selectors =
        (contentIn (evalAll σ w (st.perform act)) x).map Held.selectors ∧
        ∀ t ∈ ts, t.capture.isRun = false ∧ t.capture.isSaved = false) :
    Determines st act := by
  intro a a' b b' v w eq cv cw left right n hn bad fresh
  obtain ⟨sub, well⟩ := Identities.perform_ok laws wf formed
  obtain ⟨_, kind⟩ := nodes n hn bad fresh
  refine ⟨isVal_of_node (wf_parts well).1 hn kind, ?_⟩
  let T := st.perform act
  have place := cv.2.1.trans (eq.place.trans cw.2.1.symm)
  have took := cv.1.trans (eq.took.trans cw.1.symm)
  have same : evalAll σ v T = evalAll σ w T := by
    apply fold_eq T.tyOf T.nodes (wf_parts well).1
    intro m hm memo l r
    change contentIn (evalAll σ v T) m.name = _ at l
    change contentIn (evalAll σ w T) m.name = _ at r
    by_cases old : m ∈ st.nodes
    · rw [← l, ← r, content_sub v wf well sub m old, content_sub w wf well sub m old, eq.memo]
    by_cases ok : Computed m.kind
    · exact computed_eq place took memo T.tyOf m ok
    obtain ⟨name, ref⟩ := nodes m hm ok old
    apply ref_eq place took memo T.tyOf m ref
    rcases source eq left right with own | plain
    · exact .inl (by rw [name, own])
    · exact .inr ⟨by rw [← l, ← r, name]; exact plain.1, plain.2⟩
  exact congrArg (fun memo => contentIn memo n.name) same

private theorem ref_node (x : String) (ts : List RefTarget) (ty : σ.Ty) (n : SNode σ)
    (hn : n ∈ (st.addValue x (.ref ts) ty).nodes) (fresh : n ∉ st.nodes) :
    n.name = x ∧ n.kind = .val (.ref ts) := by
  rw [addValue_nodes] at hn
  unfold State.addNode at hn
  split at hn
  · contradiction
  · rcases List.mem_cons.mp hn with rfl | old
    · exact ⟨rfl, rfl⟩
    · contradiction

theorem form_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x r : String} {p : SPath} {ty : σ.Ty}
    (formed : (Act.form x r p ty none).formedIn st = true) :
    Determines st (.form x r p ty none) := by
  cases ver : st.rootVer r with
  | none =>
    apply Computes.determines
    apply Computes.same
    simp only [State.perform, State.formRef, ver]
  | some y =>
    let t : RefTarget :=
      { cond := [], root := r, ver := y, path := p.canonical st.canon,
        projection := st.projectionOf r }
    apply ref_determined laws wf formed x [t]
    · intro n hn _ fresh
      simp only [State.perform, State.formRef, ver] at hn
      exact ref_node x [t] ty n hn fresh
    · intro a a' _ _ _ _ eq left right
      obtain ⟨_, _, live, _, _, keys, _⟩ := left
      obtain ⟨_, _, live', _, _, keys', _⟩ := right
      refine .inr ⟨?_, ?_⟩
      · rw [keys, keys']
        unfold rootKeys
        cases formal : st.formal? r with
        | none => simp only [rootSource, formal, eq.place]
        | some d =>
          rw [BindingKeys.source_at formal live, BindingKeys.source_at formal live']
          simp only [ArrivalAt.capture, eq.place, eq.entry]
      intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨rfl, rfl⟩

theorem part_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x r : String} {p : SPath} {ty : σ.Ty}
    (formed : (Act.refPart x r p ty).formedIn st = true) :
    Determines st (.refPart x r p ty) := by
  let ts := (st.targetsOf st.nodes.length r).filterMap (st.partTarget (st.canon r) (p.canonical st.canon))
  apply ref_determined laws wf formed x ts
  · exact fun n hn _ fresh => ref_node x ts ty n hn fresh
  · intro _ _ _ _ _ _ eq left right
    obtain ⟨_, _, _, _, _, _, _, keys, _⟩ := left
    obtain ⟨_, _, _, _, _, _, _, keys', _⟩ := right
    refine .inr ⟨by rw [keys, keys', eq.memo], ?_⟩
    intro t ht
    obtain ⟨u, _, part⟩ := List.mem_filterMap.mp ht
    unfold State.partTarget at part
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp part
    cases u.capture <;> exact ⟨rfl, rfl⟩

private theorem source_eq (place : a.place = a'.place) (entry : a.entry = a'.entry) {r : String} {h k : Held}
    (left : rootSource st a r = some h) (right : rootSource st a' r = some k) : h = k := by
  unfold rootSource at left right
  rw [place] at left
  cases d : st.formal? r with
  | none =>
    rw [d] at left right
    exact Option.some.inj (left.symm.trans right)
  | some f =>
    rw [d] at left right
    dsimp only at left right
    obtain ⟨_, _, left⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_, _, right⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨_, _, cap⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_, _, cap'⟩ := Option.bind_eq_some_iff.mp right
    change a.capture f = some h at cap
    change a'.capture f = some k at cap'
    unfold ArrivalAt.capture at cap cap'
    rw [place, entry] at cap
    exact Option.some.inj (cap.symm.trans cap')

private theorem selection_eq {α : Type} (tc : TypeCells α) (s : Store) (base : Place) (ty : α)
    {get get' : String → Option Held} (sel : Capture) (keys : List Place)
    (same : ∀ x ∈ sel.operands, get x = get' x) :
    selectionAt tc s base ty get sel keys = selectionAt tc s base ty get' sel keys := by
  cases sel with
  | interval mode lo hi parent =>
    have l := same lo (by simp [Capture.operands, Capture.positions])
    have h := same hi (by simp [Capture.operands, Capture.positions])
    cases parent with
    | none => simp only [selectionAt, selectorPlaces, offsetIn, intervalSource, l, h]
    | some x =>
      have p := same x (by simp [Capture.operands, Capture.positions, Capture.parent?])
      simp only [selectionAt, selectorPlaces, offsetIn, intervalSource, l, h, p]
  | page i | segment i =>
    have atI := same i (by simp [Capture.operands, Capture.positions])
    simp only [selectionAt, selectorPlaces, offsetIn, atI]
  | _ => rfl

/-- The newly introduced extent need not agree yet. Only the base path
and the operands of the selector contribute to the ordered capture. -/
theorem range_of_positions (place : a.place = a'.place) (entry : a.entry = a'.entry)
    (store : a.store = a'.store) {x r : String} {p : SPath} {ty : σ.Ty}
    {sel : Capture} {e : Term}
    (indices : ∀ i ∈ (p.canonical st.canon).subscripts,
      contentIndex (evalAll σ v st) i = contentIndex (evalAll σ w st) i)
    (inputs : ∀ i ∈ (sel.canonical st.canon).operands,
      contentIn (evalAll σ v st) i = contentIn (evalAll σ w st) i)
    (left : rangeAt σ st v a x r p ty sel e = true)
    (right : rangeAt σ st w a' x r p ty sel e = true) : v.own x = w.own x := by
  obtain ⟨tc, ver, base, q, src, b, g, c, y, ty', pos, source, atB, selected, own, _⟩ := rangeAt_parts left
  obtain ⟨tc', ver', base', q', src', b', g', c', y', ty'', pos', source', atB', selected', own', _⟩ :=
    rangeAt_parts right
  obtain rfl := Option.some.inj (c.symm.trans c')
  obtain rfl := Option.some.inj (y.symm.trans y')
  obtain rfl := Option.some.inj (ty'.symm.trans ty'')
  rw [place] at pos
  obtain rfl := Option.some.inj (pos.symm.trans pos')
  obtain rfl := source_eq place entry source source'
  unfold runBase at atB atB'
  simp only [store, selectedPlace_congr (σ := σ) indices] at atB
  obtain rfl := Option.some.inj (atB.symm.trans atB')
  rw [store, selection_eq _ _ _ _ _ _ inputs] at selected
  obtain rfl := Option.some.inj (selected.symm.trans selected')
  exact own.trans own'.symm

theorem Agree.range (eq : Agree st a a' v w) {x r : String} {p : SPath} {ty : σ.Ty}
    {sel : Capture} {e : Term}
    (left : rangeAt σ st v a x r p ty sel e = true)
    (right : rangeAt σ st w a' x r p ty sel e = true) : v.own x = w.own x := by
  exact range_of_positions eq.place eq.entry eq.store (fun _ _ => by rw [eq.memo])
    (fun _ _ => by rw [eq.memo]) left right

theorem range_extent {x r : String} {p : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (left : rangeAt σ st v a x r p ty sel e = true)
    (right : rangeAt σ st w a' x r p ty sel e = true) (same : v.own x = w.own x) :
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) e =
    evalInt σ.toRelSetting (frameOf σ st (evalAll σ w st) a'.entry a'.store a'.history) e := by
  obtain ⟨_, _, own, len, count⟩ := ValueActs.rangeAt_spec left
  obtain ⟨_, _, own', len', count'⟩ := ValueActs.rangeAt_spec right
  obtain rfl := Option.some.inj (own.symm.trans (same.trans own'))
  cases Option.some.inj (len.symm.trans len')
  exact count.trans count'.symm

theorem Agree.slice (eq : Agree st a a' v w) {x r lo hi : String} {ty : σ.Ty}
    {mode : RangeMode} {e : Term}
    (left : sliceAt σ st v a x r mode lo hi ty e = true)
    (right : sliceAt σ st w a' x r mode lo hi ty e = true) : v.own x = w.own x := by
  unfold sliceAt at left right
  dsimp only at left right
  rw [eq.memo, eq.store] at left
  split at left
  · rename_i target run
    rw [target, run] at right
    simp only [Bool.and_eq_true] at left right
    exact (sameHeld_eq left.1.2).trans (sameHeld_eq right.1.2).symm
  · contradiction

theorem Agree.entries (eq : Agree st a a' v w) {x map set : String} {ty : σ.Ty} {e : Term}
    (left : mapEntriesAt σ st v a x map set ty e = true)
    (right : mapEntriesAt σ st w a' x map set ty e = true) : v.own x = w.own x := by
  obtain ⟨_, _, _, _, _, _, _, hm, hs, hk, _, _, _, own, _⟩ := mapEntriesAt_parts left
  obtain ⟨_, _, _, _, _, _, _, hm', hs', hk', _, _, _, own', _⟩ := mapEntriesAt_parts right
  rw [eq.memo] at hm hs
  cases Option.some.inj (hm.symm.trans hm')
  cases Option.some.inj (hs.symm.trans hs')
  rw [eq.store] at hk
  obtain rfl := Option.some.inj (hk.symm.trans hk')
  exact own.trans own'.symm

private theorem run_node (x len : String) (ts : List RefTarget) (ty : σ.Ty) (n : SNode σ)
    (hn : n ∈ ((st.addValue x (.ref ts) ty).addValue len (.extent x) (σ.int 64 false)).nodes)
    (bad : ¬ Computed n.kind) (fresh : n ∉ st.nodes) :
    n.name = x ∧ n.kind = .val (.ref ts) :=
  ref_node x ts ty n (Computes.value len (.extent x) (σ.int 64 false) trivial n hn bad) fresh

theorem slice_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x len r lo hi : String} {ty : σ.Ty} {mode : RangeMode} {e : Term}
    (formed : (Act.slice x len r mode lo hi ty e).formedIn st = true) :
    Determines st (.slice x len r mode lo hi ty e) := by
  let ts := (st.targetsOf st.nodes.length r).filterMap
    (st.sliceTarget (st.canon r) mode (st.canon lo) (st.canon hi))
  apply ref_determined laws wf formed x ts
  · intro n hn bad fresh
    simp only [State.perform, State.slice, addFact_nodes] at hn
    exact run_node x len ts ty n hn bad fresh
  · intro _ _ _ _ _ _ eq left right
    obtain ⟨_, _, l, _⟩ := left
    obtain ⟨_, _, r', _⟩ := right
    exact .inl (eq.slice l r')

theorem entries_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x len map set : String} {ty : σ.Ty} {e : Term}
    (formed : (Act.entries x len map set ty e).formedIn st = true) :
    Determines st (.entries x len map set ty e) := by
  let ts := (st.targetsOf st.nodes.length map).filterMap (st.entriesTarget (st.canon map) (st.canon set))
  apply ref_determined laws wf formed x ts
  · intro n hn bad fresh
    simp only [State.perform, State.selectEntries, addFact_nodes] at hn
    exact run_node x len ts ty n hn bad fresh
  · intro _ _ _ _ _ _ eq left right
    obtain ⟨_, _, l⟩ := left
    obtain ⟨_, _, r⟩ := right
    exact .inl (eq.entries l r)

theorem range_determined (laws : StateLaws σ) (wf : st.WellFormed = true)
    {x len root : String} {p : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (formed : (Act.formRange x len root p ty sel e).formedIn st = true) :
    Determines st (.formRange x len root p ty sel e) := by
  cases ver : st.rootVer root with
  | none =>
    apply Computes.determines
    apply Computes.same
    simp only [State.perform, State.formRange, ver]
  | some y =>
    let t : RefTarget :=
      { cond := [], root, ver := y, path := p.canonical st.canon,
        capture := sel.canonical st.canon, projection := st.projectionOf root }
    apply ref_determined laws wf formed x [t]
    · intro n hn bad fresh
      simp only [State.perform, State.formRange, ver, addFact_nodes] at hn
      exact run_node x len [t] ty n hn bad fresh
    · intro _ _ _ _ _ _ eq left right
      obtain ⟨_, _, l, _⟩ := left
      obtain ⟨_, _, r, _⟩ := right
      exact .inl (eq.range l r)

end Kernel.DescribeProof.ArgumentReplay
