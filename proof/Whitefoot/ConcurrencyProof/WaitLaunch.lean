module

public import Whitefoot.ConcurrencyProof.WaitPoints

/-! # Numbered wait flags at launches

A run keeps the order of its source positions. Every iteration of a
loop reads the same static member. Both cases also carry each reason
to the enclosing member or function. -/

@[expose] public section


namespace Kernel.WaitPoints

open WaitCalls SourceJoins RowReasons

variable {c : SiteCode} {p : SourcePt} {s : SourceSite} {act : ActId} {ty : SourceTyping}
  {Q : Type} {views : SourcePt → SiteView Q}

private theorem mapped {A B E : Type} {f : A → Except E B} :
    ∀ {xs : List A} {ys : List B}, xs.mapM f = .ok ys → ∀ {i : Nat} {y}, ys[i]? = some y →
      ∃ x, xs[i]? = some x ∧ f x = .ok y
  | [], ys, h, i, y, at' => by
    rw [List.mapM_nil] at h
    cases h
    simp at at'
  | x :: xs, ys, h, i, y, at' => by
    rw [List.mapM_cons] at h
    cases first : f x with
    | error _ => rw [first] at h; cases h
    | ok z =>
      cases rest : xs.mapM f with
      | error _ => rw [first, rest] at h; cases h
      | ok zs =>
        rw [first, rest] at h
        cases h
        cases i with
        | zero =>
          have eq : z = y := Option.some.inj at'
          exact ⟨x, rfl, eq ▸ first⟩
        | succ i => exact mapped rest (i := i) at'

private theorem at_launch (site : c.siteAt p = some s) : Flag c p ↔ At c p.fn p.inside := by
  have here := List.find?_some site
  unfold Flag
  cases role : p.caller with
  | none => rfl
  | some r =>
    cases r with
    | call _ => cases form : s.form <;> simp [form, role] at here
    | member _ | launch _ _ _ => rfl

private theorem back {q : SourcePt} (site : c.siteAt p = some s) (plain : q.caller = none)
    (name : q.fn = p.fn) : Flag c (backTo p.inside q) → Flag c p := by
  rw [at_launch site]
  cases inside : p.inside with
  | none =>
    change Flag c q → (c.base.source.fn? p.fn).any (·.waits) = true
    rw [plain_flag plain, name]
    exact id
  | some w => exact next_flag.mp

private theorem child (h : Checks c ty) (tells : ViewsTellWaits c views)
    (site : c.siteAt p = some s) (good : c.Good p) (i : Nat) (m : SoloMember)
    (index : s.solo[if s.form = .run then i else 0]? = some m)
    (within : ∀ w, p.inside = some w → w.region <+: m.region)
    (flag : Region c s.fn m.region) : Flag c p ∧ ((views p).member i).mayWait = true := by
  obtain ⟨f, fn, pos, under, reason⟩ := flag
  refine ⟨?_, tells p s site f fn i m index (reason.marked under s.outer)⟩
  have at' := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at'
  have named : c.base.source.fn? p.fn = some f := by rw [← at'.1.1]; exact fn
  rw [at_launch site]
  cases inside : p.inside with
  | none =>
    change (c.base.source.fn? p.fn).any (·.waits) = true
    rw [named]
    exact reason.declared h.calls h.accepts (List.mem_of_find?_eq_some fn)
  | some w =>
    have near := ((launching site good).inside w inside).2.1
    exact ⟨f, near.symm.trans named, pos, (within w inside).trans under, reason⟩

private theorem group {ms : List (SourcePt × List (String × Held))} {cs : List Cell} {q : SourcePt}
    (site : c.siteAt p = some s) (plain : q.caller = none) (name : q.fn = p.fn)
    (each : ∀ (i : Nat) e, ms[i]? = some e → Flag c e.1 → Flag c p ∧ ((views p).member i).mayWait = true) :
    Flows c p (.overlap ms cs (backTo p.inside q)) ∧
      Indexed c (views p) (.overlap ms cs (backTo p.inside q)) := by
  constructor
  · intro no
    refine ⟨(fun h => nomatch h), fun e mem flag => ?_, fun flag => no (back site plain name flag)⟩
    obtain ⟨i, here⟩ := List.getElem?_of_mem mem
    exact no (each i e here flag).1
  · intro es cells next eq
    cases eq
    exact fun i e here flag => (each i e here flag).2

theorem launch (h : Checks c ty) (tells : ViewsTellWaits c views)
    (site : c.siteAt p = some s) (good : c.Good p) :
    RowFinishes (fun ctl => Flows c p ctl ∧ Indexed c (views p) ctl)
      (siteRow c.base.params c.base.source s p act) := by
  have at' := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at'
  obtain ⟨⟨name, first⟩, _⟩ := at'
  obtain ⟨f, fn, _, _⟩ := h.formed s (List.mem_of_find?_eq_some site)
  cases form : s.form with
  | run =>
    simp only [siteRow, fn, form]
    split
    · split
      · exact .outside _
      · rename_i ms made
        split
        · exact .outside _
        · refine .finish _ (group (views := views) site rfl name ?_)
          intro i e here flag
          obtain ⟨pos, index, member⟩ := mapped made here
          refine child h tells site good i (.statement s.first pos) ?_
            (fun _ inside => run_under site good form inside (List.mem_of_getElem? index)) ?_
          · simp only [SourceSite.solo, form, ↓reduceIte, List.getElem?_map, index, Option.map_some]
          · obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := siteMember_entry member
            · rw [entry] at flag
              exact flag
            · rw [entry] at flag
              exact next_flag.mp flag
    · refine readRefs_finishes _ (fun refs => .finish _ ⟨?_, ?_⟩) _ _
      · intro no
        refine ⟨(fun h => nomatch h), fun flag => no ((at_launch site).2 flag)⟩
      · intro es cs q eq
        cases eq
  | loop | certified =>
    simp only [siteRow, fn, form]
    split
    · refine .finish _ (group (views := views) site rfl name ?_)
      intro i e here flag
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? here)
      refine child h tells site good i (.iteration s.first) (by simp [form, SourceSite.solo]) ?_ (next_flag.mp flag)
      intro w inside
      have under := ((launching site good).inside w inside).2.2
      rw [← first] at under
      exact under.trans (List.prefix_append _ _)
    · exact .outside _

end Kernel.WaitPoints
