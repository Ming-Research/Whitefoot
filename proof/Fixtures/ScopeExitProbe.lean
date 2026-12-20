import Fixtures.ScopeExitResearch

/-! # Checking the original scope exit statement before the corrections (#1071) -/

set_option Elab.async false

namespace OwnFixture.ScopeExitResearch
open Kernel

private theorem walksSame (n : Nat) : walkF cells n = walkF statusCells n := by
  induction n with
  | zero => funext t v; rfl
  | succ n ih =>
    funext t v
    simp only [walkF, ih]
    rfl

private theorem creates (L : Lowered) (h : L.patch = []) (e : Env) :
    CreationsWalkTheirType L e statusCells L.prog (fun p => some p) := by
  intro m s st f store evs k w v d n hr hx
  obtain ⟨fn, j, b, node, x, src, t, hp, hb, hn, he, hw⟩ :=
    lowering_creationsWalkTheirType L h e m s st f store evs k w v d n hr hx
  refine ⟨fn, j, b, node, x, src, t, hp, hb, hn, he, hw.trans ?_⟩
  funext a
  exact congrFun (congrFun (walksSame (a.size + 1)) t) a

private theorem reachedSteps (L : Lowered) {ss : List StrandId} {m n : Machine Pt}
    (h : steps L m ss = some n) : Reaches L env m n := by
  induction ss generalizing m with
  | nil =>
    change some m = some n at h
    cases Option.some.inj h
    exact Reaches.refl _
  | cons s ss ih =>
    cases he : stepBy L env m s with
    | none => simp [steps, he] at h
    | some u =>
      refine Reaches.step m u n (.strand s) he (ih ?_)
      simpa only [steps, he, Option.bind_some] using h

private def run (tc : TypeCells T) (L : Lowered) : Realized Lowered Pt T :=
  ⟨L, env, tc, L.pr, L.prog, some, fun _ _ => Sym.own⟩

private theorem reached {tc : TypeCells T} {L : Lowered}
    (law : LawfulCells tc) (create : ∀ e, CreationsWalkTheirType L e tc L.prog some)
    (empty : ∀ i j q, L.pr i j q = false)
    (hs : statics tc L = true) (hw : realized tc L = true)
    {ss : List StrandId} {m : Machine Pt} (hm : atStep L ss = some m) :
    (run tc L).Reached m := by
  simp only [statics, Bool.and_eq_true] at hs
  unfold realized at hw
  refine ⟨?_, ?_, reachedSteps L hm, hs.1.2⟩
  · refine realizes_of_walk hs.1.1.1 rfl create law hs.1.1.2
      (ins := fun fn b => (analyzeBody tc (L.pr fn) b).pass.ins)
      (fun _ _ _ => rfl) hw ?_ ?_ env
    · intro x h
      simp only [Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · intro m _ _ _ _ _ _ fn j _ p q h
      exact False.elim (Bool.false_ne_true ((empty fn j _).symm.trans h))
  · intro _ _ _ _ fn j _ _ q h
    exact False.elim (Bool.false_ne_true ((empty fn j q).symm.trans h))

/-- Both sources have just one frame on each strand. The empty target map
witnesses sharing for these exact locations. -/
private def single (tc : TypeCells T) (L : Lowered) (m : Machine Pt) (st : Strand Pt)
    (checkSharing : Bool) : Bool :=
  match st.frames with
  | [f] =>
    match L.prog[f.point.1]?, (run tc L).stateAt f.point.1 f.point.2 with
    | some b, some a =>
      let rt := (run tc L).rootTy st.frames m.store
      frameAgrees tc Sym.own m.store m.trace rt b f.act [] (pendingPlaces st.pending) a &&
        (!checkSharing || targetsShared tc Sym.own m.store rt b f.act (fun _ => none) a)
    | _, _ => false
  | _ => false

private theorem ofSingle {tc : TypeCells T} {L : Lowered} {m : Machine Pt} {st : Strand Pt}
    (h : single tc L m st true = true) :
    (run tc L).StackAgrees m (pendingPlaces st.pending) st.frames ∧
    ∀ f ∈ st.frames, (run tc L).SharesAt m st.frames f := by
  unfold single at h
  split at h <;> try contradiction
  next f hf =>
    split at h <;> try contradiction
    next b a hb ha =>
      rw [hf]
      simp only [hf, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      refine ⟨⟨⟨f.point.1, f.point.2, b, a, rfl, hb, ha, h.1⟩, trivial⟩, ?_⟩
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨_, _, b, a, fun _ => none, rfl, hb, ha, h.2⟩

private theorem toSingle {tc : TypeCells T} {L : Lowered} {m : Machine Pt} {st : Strand Pt}
    (h : (run tc L).StackAgrees m (pendingPlaces st.pending) st.frames)
    {f : Frame Pt} (hf : st.frames = [f]) : single tc L m st false = true := by
  rw [hf] at h
  obtain ⟨⟨fn, j, b, a, hp, hb, ha, hh⟩, _⟩ := h
  change some f.point = some (fn, j) at hp
  have hp' := Option.some.inj hp
  change L.prog[fn]? = some b at hb
  unfold single
  rw [hf]
  simp only [hp', hb, ha, Bool.not_false, Bool.true_or, Bool.and_true]
  exact hh

private theorem extract {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩

private def bad (tc : TypeCells T) (L : Lowered) (ss : List StrandId) (s : StrandId) : Bool :=
  (atStep L ss).any fun m =>
    m.record && m.strands.all (fun st => single tc L m st true) &&
    (m.strand? s).any fun st =>
      match st.pending, st.mode, st.frames with
      | [], .run, f :: _ =>
        match (run tc L).result m st f with
        | .ok _ _ (.scopeExit ..) =>
          (stepBy L env m s).any fun n =>
            n.ended.isNone && (n.strand? []).any fun t =>
              match t.frames with
              | [_] => !single tc L n t false
              | _ => false
        | _ => false
      | _, _, _ => false

private theorem fails {tc : TypeCells T} {L : Lowered} {ss : List StrandId} {s : StrandId}
    (hr : ∀ m, atStep L ss = some m → (run tc L).Reached m)
    (h : bad tc L ss s = true) : ¬ ScopeExitStepAgrees := by
  intro hscope
  unfold bad at h
  obtain ⟨m, hm, h⟩ := extract h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hrec, hall⟩, h⟩ := h
  have atStrand := fun (i : StrandId) (st : Strand Pt) (hi : m.strand? i = some st) =>
    ofSingle (List.all_eq_true.mp hall st (List.mem_of_find?_eq_some hi))
  obtain ⟨st, hst, h⟩ := extract h
  split at h <;> try contradiction
  next f rest hp hmode hfs =>
    split at h <;> try contradiction
    next store evs ends rs n hx =>
      obtain ⟨m', hstep, h⟩ := extract h
      have fromStep : (run tc L).StepFrom m s st m' :=
        ⟨hr m hm, ⟨hrec, fun _ i u hu => (atStrand i u hu).1⟩, hst, hstep,
          fun _ i u hu => (atStrand i u hu).2⟩
      have after := hscope _ _ _ (run tc L) m m' s st f rest store evs ends rs n fromStep hp hmode hfs hx
      obtain ⟨hend, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨t, ht, h⟩ := extract h
      split at h <;> try contradiction
      next g hg =>
        have hg' := toSingle (after.2 (Option.isNone_iff_eq_none.mp hend) [] t ht) hg
        simp [hg'] at h

theorem stateWrite : ¬ ScopeExitStepAgrees := by
  refine fails (tc := cells) (L := storeState (strct [])) (ss := [[], [], []]) (s := [])
    (fun _ h => reached cells_lawful (lowering_creationsWalkTheirType _ rfl) (fun _ _ _ => rfl)
      (by decide +kernel) (by decide +kernel) h) (by decide +kernel)

private theorem status_lawful : LawfulCells statusCells :=
  ⟨cells_lawful.1, cells_lawful.2.1, cells_lawful.2.2.1, cells_lawful.2.2.2.1,
    cells_lawful.2.2.2.2.1, cells_lawful.2.2.2.2.2⟩

private theorem backedge_walk : realized statusCells (interference true) = true := by
  decide +kernel

theorem backedge : ¬ ScopeExitStepAgrees := by
  refine fails (tc := statusCells) (L := interference true)
    (ss := List.replicate 13 [] ++ [[0], [0]]) (s := [0])
    (fun _ h => reached (tc := statusCells) (L := interference true)
      status_lawful (creates (interference true) rfl) (fun _ _ _ => rfl)
      (by decide +kernel) backedge_walk h) (by decide +kernel)

#standard_axioms_only OwnFixture.ScopeExitResearch.stateWrite OwnFixture.ScopeExitResearch.backedge

end OwnFixture.ScopeExitResearch
