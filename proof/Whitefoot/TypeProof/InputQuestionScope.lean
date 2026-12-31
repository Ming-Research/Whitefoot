module

public import Whitefoot.TypeProof.InputConstSlots
public import Whitefoot.TypeProof.InputExpand

/-! # The written types TYPE-9's questions read on a module's restricted input (#1662)

Two readers of the question list run over a kept declaration's written
tokens. `rawExchanges` looks up each written function argument and expands
the type an exchange carries. `callTypeSites` expands a call's type
arguments one at a time in one memo and keeps the site of each. Both read the
same in the restricted program and in the original, and give types that name
only nominals the two inventories agree on. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView Site)
open ModuleTables (Known)
open InputTyping (filterMap_congr_mem)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId} {u0 : Modules.BoundUnit}

/-! ## Expansions from one memo -/

/-- A token covered in its record is covered in its scope. -/
theorem covered_of_tokCov {sc : NameScope} {t : Modules.WTok}
    (h : TokCov sc.f (sc.p.view sc.f) t) : Covered sc t := by
  cases t with
  | name q k => exact name_covered h none default
  | _ => exact True.intro

/-- A memo both programs' expansions can start from, whose lists are known. -/
def SharedMemo (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId)
    (memo : BindingMemo) : Prop :=
  Holds [] memo ∧ MemoKnown pr l3 p m memo

theorem sharedMemo_empty : SharedMemo pr l3 p m [] :=
  ⟨Holds.empty, fun _ _ _ h _ => nomatch h⟩

/-- A covered list expands alike from a shared memo, leaves one, and gives
known types. -/
theorem expand_shared (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) (pt : Point) (site : Site)
    {items : List Modules.TyW} (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov f (p.view f) t)
    {memo : BindingMemo} (hg : SharedMemo pr l3 p m memo) :
    (expandArgsAt (FullArguments.bound (NameScope.of pr l3 (read p m).program n f d).p + 1)
        (NameScope.of pr l3 (read p m).program n f d) pt site items).run memo =
      (expandArgsAt (FullArguments.bound (NameScope.of pr l3 p n f d).p + 1) (NameScope.of pr l3 p n f d) pt site items).run memo ∧
    SharedMemo pr l3 p m
      ((expandArgsAt (FullArguments.bound (NameScope.of pr l3 p n f d).p + 1) (NameScope.of pr l3 p n f d) pt site items).run memo).2 ∧
    ∀ xs, ((expandArgsAt (FullArguments.bound (NameScope.of pr l3 p n f d).p + 1) (NameScope.of pr l3 p n f d) pt site
        items).run memo).1.1 = some xs → XKnown (key p m) xs := by
  have K : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  have pQ : ExpansionMemo.Path (onto (read p m).program (NameScope.of pr l3 p n f d)) []
      (FullArguments.bound (read p m).program + 1) := ExpansionMemo.Path.start _
  have pP : ExpansionMemo.Path (NameScope.of pr l3 p n f d) [] (FullArguments.bound p + 1) :=
    ExpansionMemo.Path.start _
  obtain ⟨_, A, _⟩ := runs L C.source (supply C.source hm) (FullArguments.bound p + 1)
    (FullArguments.bound (read p m).program + 1)
  obtain ⟨e, hh, _⟩ := A [] _ K pQ pP pt site items cov memo hg.1
  obtain ⟨hk, kx⟩ := covered_args_keeps C L h (FullArguments.bound p + 1) (pt := pt) (site := site)
    (items := items) (fun w hw t ht => covered_of_tokCov (cov w hw t ht)) memo hg.2
  exact ⟨e, ⟨hh, hk⟩, kx⟩

/-! ## Raw exchanges -/

private theorem rawIn_tail {pt0 : Point} {s0 : Site} {pt : Point} {s : Site}
    {q : Modules.Path} {k a : Nat} {rest : Modules.TyW} : ∀ {w : Modules.TyW},
    (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 w → ∀ t ∈ rest, t ∈ w
  | [], h => by simp [rawIn] at h
  | t :: ws, h => by
    intro x hx
    cases t with
    | fnArg q' k' a' =>
      have h' : (pt, s, q, k, a, rest) ∈ (pt0, s0, q', k', a', ws) :: rawIn pt0 s0 ws := h
      rcases List.mem_cons.mp h' with e | h'
      · simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, _, _, _, rfl⟩ := e
        exact List.mem_cons_of_mem _ hx
      · exact List.mem_cons_of_mem _ (rawIn_tail h' x hx)
    | _ =>
      have h' : (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 ws := h
      exact List.mem_cons_of_mem _ (rawIn_tail h' x hx)

/-- The tokens after a written function argument are covered. -/
private theorem raw_tail_covered (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {pt : Point} {s : Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, s, q, k, a, rest) ∈ rawTokens sc.d) : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := by
  unfold rawTokens at hx
  obtain ⟨⟨i, pt', s', q', k', a', rest'⟩, hi, e⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨_, _, _, _, _, rfl⟩ := e
  obtain ⟨⟨pt0, w, s0⟩, hw, hin⟩ := List.mem_flatMap.mp (List.of_mem_zip hi).2
  exact fun t ht => kept_items fmt h pt0 w s0 hw t (rawIn_tail hin t ht)

theorem rawExchanges_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) (sub : Ty → Ty) :
    rawExchanges (NameScope.of pr l3 (read p m).program n f d) sub =
      rawExchanges (NameScope.of pr l3 p n f d) sub := by
  have K : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  have fmt := C.source
  have dq : (NameScope.of pr l3 (read p m).program n f d).d = d := rfl
  have dp : (NameScope.of pr l3 p n f d).d = d := rfl
  have lq : (NameScope.of pr l3 (read p m).program n f d).l3 = l3 := rfl
  have lp : (NameScope.of pr l3 p n f d).l3 = l3 := rfl
  simp only [rawExchanges, dq, dp, lq, lp]
  refine filterMap_congr_mem fun x hx => ?_
  obtain ⟨j, pt, site, q, k, a, rest⟩ := x
  have hr : (pt, site, q, k, a, rest) ∈ rawTokens d := (List.of_mem_zip hx).2
  have lk : Kernel.lookup (NameScope.of pr l3 (read p m).program n f d) (fnArgUse q pt site) =
      Kernel.lookup (NameScope.of pr l3 p n f d) (fnArgUse q pt site) :=
    (fnHead_name C L hm K (raw_token_covered fmt K hr) pt site).1
  dsimp only
  simp only [lk]
  cases hf : fnArgumentItems k a rest with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some y =>
    obtain ⟨qualifier, items, tail⟩ := y
    have ex : expandArgs (NameScope.of pr l3 (read p m).program n f d) pt site items =
        expandArgs (NameScope.of pr l3 p n f d) pt site items :=
      (args_agree L fmt (supply fmt hm) K pt site fun w hw t ht =>
        raw_tail_covered fmt K hr t (fnArgument_sub hf w hw t ht)).1
    simp only [Option.bind_eq_bind, Option.bind_some, ex]

theorem rawExchanges_known (C : Checked pr l3 p u0) (L : Lookups pr l3 p m)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) :
    ∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges (NameScope.of pr l3 p n f d) id →
      ∀ u, q.placed = .value u → Known (key p m) u := by
  intro pt owner q site mem u eq
  have K : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  obtain ⟨⟨j, pt', site', q', k, a, rest⟩, hx, e⟩ := List.mem_filterMap.mp mem
  have hr : (pt', site', q', k, a, rest) ∈ rawTokens d := (List.of_mem_zip hx).2
  dsimp only at e
  split at e
  · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨qualifier, items, tail⟩, hf, e⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at e
    split at e
    · rename_i t hexp
      have kn := covered_expanded_known C L h (pt := pt') (site := site') (items := items)
        (fun w hw t ht => covered_of_tokCov
          (raw_tail_covered C.source K hr t (fnArgument_sub hf w hw t ht))) _ hexp
      cases e
      cases eq
      exact kn.of_mem List.mem_cons_self
    · cases e
  · cases e

/-! ## The sites of a call's type arguments -/

/-- Two loops whose steps agree at every state `I` admits end alike, in a
state `J` admits. -/
theorem idLoop {α β : Type} {xs : List α} {f g : α → β → Id (ForInStep β)} {I J : β → Prop}
    (last : ∀ s, I s → J s)
    (step : ∀ x ∈ xs, ∀ s, I s → f x s = g x s ∧
      (∀ s', g x s = ForInStep.yield s' → I s') ∧ ∀ s', g x s = ForInStep.done s' → J s') :
    ∀ init, I init → (forIn xs init f : Id β) = forIn xs init g ∧ J (forIn xs init g : Id β) := by
  induction xs with
  | nil => exact fun init h => ⟨rfl, last init h⟩
  | cons x xs ih =>
    intro init h
    obtain ⟨e, more, stop⟩ := step x List.mem_cons_self init h
    rw [List.forIn_cons, List.forIn_cons, e]
    generalize hg : g x init = r at more stop ⊢
    cases r with
    | done s => exact ⟨rfl, stop s rfl⟩
    | yield s =>
      exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) s (more s rfl)

/-- `idLoop` for the loop's result read by `k`. -/
theorem idLoopRun {α β ρ : Type} {xs : List α} {f g : α → β → Id (ForInStep β)} {init : β}
    {k : β → Id ρ} {I J : β → Prop} {Q : ρ → Prop} (last : ∀ s, I s → J s)
    (step : ∀ x ∈ xs, ∀ s, I s → f x s = g x s ∧
      (∀ s', g x s = ForInStep.yield s' → I s') ∧ ∀ s', g x s = ForInStep.done s' → J s')
    (start : I init) (out : ∀ s, J s → Q (k s)) :
    Id.run (forIn xs init f >>= k) = Id.run (forIn xs init g >>= k) ∧
      Q (Id.run (forIn xs init g >>= k)) :=
  have loop := idLoop last step init start
  ⟨congrArg k loop.1, out _ loop.2⟩

/-- A written call's type arguments keep their types and sites, and the types
are known. -/
theorem callTypeSites_agree (C : Checked pr l3 p u0) (L : Lookups pr l3 p m) (hm : m ∈ p.unitModules)
    {n : ModId} {f : FileId} {d : DeclView} (h : retained p m n f d) {i : Nat} {c : Modules.CallW}
    (hc : (i, c) ∈ d.writtenCalls) {x y : TCtx}
    (hx : x.sc = NameScope.of pr l3 (read p m).program n f d) (hy : y.sc = NameScope.of pr l3 p n f d) :
    callTypeSites x i c id = callTypeSites y i c id ∧
      ∀ z ∈ callTypeSites y i c id, Known (key p m) z.1 := by
  have K : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  have cov : ∀ w ∈ (if c.targs.isEmpty then c.bare else c.targs), ∀ t ∈ w, TokCov f (p.view f) t := by
    intro w hw
    refine written_call_cov C.source K hc w ?_
    split at hw
    · exact List.mem_append_left _ hw
    · exact List.mem_append_right _ hw
  have step := fun (w : Modules.TyW) (hw : w ∈ (if c.targs.isEmpty then c.bare else c.targs))
      (memo : BindingMemo) (hg : SharedMemo pr l3 p m memo) =>
    expand_shared C L hm h (some i) c.site (items := [w])
      (fun v hv => by rw [List.mem_singleton.mp hv]; exact cov w hw) hg
  have dq : (NameScope.of pr l3 (read p m).program n f d).d = d := rfl
  have dp : (NameScope.of pr l3 p n f d).d = d := rfl
  unfold callTypeSites
  simp only [hx, hy, dq, dp]
  refine idLoopRun
    (I := fun s : Option (List (Ty × Site)) × BindingMemo × Nat × List (Ty × Site) =>
      s.1 = none ∧ SharedMemo pr l3 p m s.2.1 ∧ ∀ z ∈ s.2.2.2, Known (key p m) z.1)
    (J := fun s : Option (List (Ty × Site)) × BindingMemo × Nat × List (Ty × Site) =>
      ∀ z ∈ s.1.getD s.2.2.2, Known (key p m) z.1)
    (Q := fun r : List (Ty × Site) => ∀ z ∈ r, Known (key p m) z.1) ?_ ?_ ?_ ?_
  · rintro ⟨ret, memo, tok, out⟩ ⟨open_, _, known⟩
    have e : ret = none := open_
    subst e
    exact known
  · rintro w hw ⟨ret, memo, tok, out⟩ ⟨_, shared, known⟩
    obtain ⟨e, shared', types⟩ := step w hw memo shared
    dsimp only
    rw [e]
    generalize (expandArgsAt (FullArguments.bound (NameScope.of pr l3 p n f d).p + 1)
      (NameScope.of pr l3 p n f d) (some i) c.site [w]).run memo = r at shared' types ⊢
    obtain ⟨⟨o, faults⟩, next⟩ := r
    cases o with
    | none =>
      refine ⟨rfl, fun s' h => ?_, fun s' h => ?_⟩
      · have h' : ForInStep.done _ = ForInStep.yield s' := h
        cases h'
      · have h' : ForInStep.done _ = ForInStep.done s' := h
        cases h'
        exact fun _ hz => nomatch hz
    | some xs =>
      refine ⟨rfl, fun s' h => ?_, fun s' h => ?_⟩
      · have h' : ForInStep.yield _ = ForInStep.yield s' := h
        cases h'
        refine ⟨rfl, shared', fun z hz => ?_⟩
        rcases List.mem_append.mp hz with hz | hz
        · exact known z hz
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
          exact types xs rfl t ht
      · have h' : ForInStep.yield _ = ForInStep.done s' := h
        cases h'
  · exact ⟨rfl, sharedMemo_empty, fun _ hz => nomatch hz⟩
  · rintro ⟨ret, memo, tok, out⟩ known
    cases ret <;> exact known

end Kernel.L3.ModuleInput
