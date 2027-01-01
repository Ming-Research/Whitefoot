module

public import Whitefoot.TypeProof.ExpansionReads
public import Whitefoot.TypeProof.ReaderTransport
public import Whitefoot.TypeProof.ArgumentResolution

/-! # FN-3's expansion on a module's restricted input

FN-3's expansion of a written list (`expandArgsAt`), the resolution of its
function arguments (`resolveFnsAt`) and a binding's complete argument list
(`bindingArgsAt`) run in the restricted program and in the original, each
from its own bound. Both runs read alike: every lookup they make is covered
(`ExpansionReads`), and the bindings they enter are those of the kept
declarations. A binding entered on the current path is recorded in the memo
(`Holds`), so a binding not yet recorded is a fresh key, and the stack of
entered bindings is a list of distinct binding keys of each program
(`ExpansionMemo.Path`). Both runs therefore have depth left whenever they
enter a binding, whatever their bounds, and they enter the same bindings.
The memo does not name the program, and every list it publishes has its raw
function arguments resolved (`Plain`), so the runs agree from every memo an
expansion reaches (`Twin`). -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView Generic)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## Lists and memos -/

/-- A list whose raw function arguments are all resolved. -/
def Plain (xs : List XArg) : Prop := ∀ q items, XArg.raw q items ∉ xs

/-- A binding's published result: plain where it is a list. -/
def Out (o : Option (List XArg)) : Prop := ∀ xs, o = some xs → Plain xs

/-- One resolved argument: no raw function argument. -/
def ArgOut (o : Option XArg) : Prop := ∀ x, o = some x → ∀ q items, x ≠ .raw q items

/-- A list whose raw function arguments name paths, and hold items, that a
scope's record covers. -/
def RawsCovered (p : Modules.Program) (sc : NameScope) (xs : List XArg) : Prop :=
  ∀ q items, XArg.raw q items ∈ xs →
    SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true ∧
    ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t

/-- What one written argument expands to. -/
def ItemOut (p : Modules.Program) (sc : NameScope) (e : Except (Option Modules.Rejection) (List XArg)) : Prop :=
  ∀ xs, e = .ok xs → RawsCovered p sc xs

/-- What a written list expands to. -/
def ArgsOut (p : Modules.Program) (sc : NameScope) (r : Option (List XArg) × List Modules.Rejection) : Prop :=
  ∀ xs, r.1 = some xs → RawsCovered p sc xs

theorem Plain.cov {xs : List XArg} (h : Plain xs) (p : Modules.Program) (sc : NameScope) : RawsCovered p sc xs :=
  fun q items mem => absurd mem (h q items)

theorem plain_nil : Plain [] := fun _ _ h => nomatch h

theorem plain_cons {x : XArg} {xs : List XArg} (hx : ∀ q items, x ≠ .raw q items) (h : Plain xs) :
    Plain (x :: xs) := by
  intro q items mem
  rcases List.mem_cons.mp mem with e | mem
  · exact hx q items e.symm
  · exact h q items mem

theorem plain_append {xs ys : List XArg} (a : Plain xs) (b : Plain ys) : Plain (xs ++ ys) := by
  intro q items mem
  rcases List.mem_append.mp mem with h | h
  · exact a q items h
  · exact b q items h

theorem plain_app {bsc : NameScope} {b : DeclView} {app : List XArg}
    (h : bindingApplication bsc b = some app) : Plain app := by
  intro q items mem
  unfold bindingApplication at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨xs, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨a, _, e⟩ := List.mem_filterMap.mp mem
  cases a <;> simp [Argument.toXArg, typePart] at e

theorem plain_mark (r : DeclRef) {es : List XArg} (h : Plain es) : Plain (markEntries r es) := by
  intro q items mem
  unfold markEntries at mem
  obtain ⟨⟨j, x⟩, hx, e⟩ := List.mem_map.mp mem
  have hx' : x ∈ es := (List.of_mem_zip hx).2
  cases x with
  | raw q' items' => exact h q' items' hx'
  | entry f args o => cases o <;> first | cases e | simp at e
  | _ => first | cases e | simp at e

theorem plain_forwarded (sc : NameScope) (gi : Nat) (g : Generic) : Plain (forwardedArgs sc gi g) := by
  intro q items mem
  unfold forwardedArgs at mem
  rcases List.mem_append.mp mem with a | b
  · obtain ⟨x, _, e⟩ := List.mem_map.mp a
    try dsimp only at e
    split at e <;> cases e
  · obtain ⟨⟨k, n⟩, _, e⟩ := List.mem_filterMap.mp b
    try dsimp only at e
    split at e <;> cases e

theorem member_plain {b : DeclView} {j : Nat} {xs : List XArg} {x : XArg} (h : Plain xs)
    (e : bindingMemberArg b j xs = some x) : ∀ q items, x ≠ .raw q items := by
  intro q items ex
  subst ex
  exact h q items (List.mem_of_getElem? e)

theorem rawCov_tail {sc : NameScope} {x : XArg} {xs : List XArg} (h : RawsCovered p sc (x :: xs)) : RawsCovered p sc xs :=
  fun q items mem => h q items (List.mem_cons_of_mem _ mem)

theorem rawCov_flatten {sc : NameScope} {gs : List (List XArg)} (h : ∀ g ∈ gs, RawsCovered p sc g) :
    RawsCovered p sc gs.flatten := by
  intro q items mem
  obtain ⟨g, hg, hm⟩ := List.mem_flatten.mp mem
  exact h g hg q items hm

/-- Every list of a complete option list stands as a success among the
results it collects. -/
theorem options_ok {ε α : Type} : ∀ {rs : List (Except ε α)} {gs : List α},
    rs.mapM Except.toOption = some gs → ∀ g ∈ gs, Except.ok g ∈ rs
  | [], gs, h, g, hg => by
    rw [List.mapM_nil] at h
    cases h
    cases hg
  | r :: rs, gs, h, g, hg => by
    rw [List.mapM_cons] at h
    cases r with
    | error e => first | cases h | simp [Except.toOption] at h
    | ok a =>
      cases hr : rs.mapM Except.toOption with
      | none => rw [hr] at h; first | cases h | simp [Except.toOption] at h
      | some bs =>
        rw [hr] at h
        cases h
        rcases List.mem_cons.mp hg with rfl | hg
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (options_ok hr g hg)

theorem lookup_push {k j : BindingKey} {v : Option (List XArg)} {s : BindingMemo} :
    ((k, v) :: s).lookup j = if j = k then some v else s.lookup j := by
  by_cases e : j = k
  · subst e
    simp
  · have miss : (j == k) = false := by simp [e]
    simp [List.lookup_cons, miss, e]

/-- What a memo holds during one expansion: a record of every binding on
the stack `S`, and only plain published lists. -/
structure Holds (S : List BindingKey) (s : BindingMemo) : Prop where
  busy : ∀ k ∈ S, s.lookup k ≠ none
  plain : ∀ k xs, s.lookup k = some (some xs) → Plain xs

theorem Holds.empty : Holds [] [] := ⟨fun _ h => (nomatch h), fun _ _ h => by cases h⟩

theorem Holds.push {S : List BindingKey} {s : BindingMemo} (h : Holds S s) {k : BindingKey}
    {v : Option (List XArg)} (pv : Out v) : Holds S ((k, v) :: s) := by
  refine ⟨fun j hj => ?_, fun j xs hit => ?_⟩
  · rw [lookup_push]
    split
    · simp
    · exact h.busy j hj
  · rw [lookup_push] at hit
    split at hit
    · exact pv xs (Option.some.inj hit)
    · exact h.plain j xs hit

theorem Holds.enter {S : List BindingKey} {s : BindingMemo} (h : Holds S s) (k : BindingKey) :
    Holds (k :: S) ((k, none) :: s) := by
  have h' := h.push (k := k) (v := none) (fun _ e => by cases e)
  refine ⟨fun j hj => ?_, h'.plain⟩
  rcases List.mem_cons.mp hj with rfl | hj
  · rw [lookup_push, ite_eq_left rfl]
    simp
  · exact h'.busy j hj

theorem Holds.pop {S : List BindingKey} {s : BindingMemo} {k : BindingKey} (h : Holds (k :: S) s) :
    Holds S s :=
  ⟨fun j hj => h.busy j (List.mem_cons_of_mem _ hj), h.plain⟩

/-! ## Runs that agree -/

/-- Two runs that agree from every memo `Holds S` admits, keep it, and give
a result `P` admits. -/
def Twin {α : Type} (S : List BindingKey) (P : α → Prop) (a b : StateM BindingMemo α) : Prop :=
  ∀ s, Holds S s → a.run s = b.run s ∧ Holds S (b.run s).2 ∧ P (b.run s).1

section Twins
variable {α β : Type} {S : List BindingKey}

private theorem run_bind_eq (a : StateM BindingMemo α) (f : α → StateM BindingMemo β) (s : BindingMemo) :
    (a >>= f).run s = (f (a.run s).1).run (a.run s).2 := by
  rw [StateT.run_bind]
  rfl

theorem Twin.ret {P : α → Prop} (x : α) (hx : P x) :
    Twin S P (Pure.pure x : StateM BindingMemo α) (Pure.pure x) :=
  fun _ hs => ⟨rfl, hs, hx⟩

theorem Twin.next {Q : α → Prop} {P : β → Prop} {a b : StateM BindingMemo α}
    {f g : α → StateM BindingMemo β} (first : Twin S Q a b) (rest : ∀ x, Q x → Twin S P (f x) (g x)) :
    Twin S P (a >>= f) (b >>= g) := by
  intro s hs
  obtain ⟨e, h1, q1⟩ := first s hs
  obtain ⟨e2, h2, p2⟩ := rest _ q1 _ h1
  rw [run_bind_eq, run_bind_eq, e]
  exact ⟨e2, h2, p2⟩

theorem Twin.each {P : β → Prop} {f g : α → StateM BindingMemo β} :
    ∀ (l : List α), (∀ x ∈ l, Twin S P (f x) (g x)) →
      Twin S (fun ys => ∀ y ∈ ys, P y) (l.mapM f) (l.mapM g)
  | [], _ => by
    simp only [List.mapM_nil]
    exact Twin.ret [] (fun _ h => nomatch h)
  | x :: xs, h => by
    simp only [List.mapM_cons]
    refine Twin.next (h x List.mem_cons_self) fun y hy => ?_
    refine Twin.next (Twin.each xs fun z hz => h z (List.mem_cons_of_mem _ hz)) fun ys hys => ?_
    refine Twin.ret _ fun w hw => ?_
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hy
    · exact hys w hw

private theorem read_hit {k : BindingKey} {v : Option (List XArg)} {s : BindingMemo}
    {read : Unit → StateM BindingMemo (Option (List XArg))} (hit : s.lookup k = some v) :
    (readBinding k read).run s = (v, s) := by
  have start : (get : StateM BindingMemo BindingMemo).run s = (s, s) := rfl
  rw [readBinding, ExpansionMemo.run_bind start]
  simp only [hit]
  rfl

private theorem read_miss {k : BindingKey} {v : Option (List XArg)} {s s' : BindingMemo}
    {read : Unit → StateM BindingMemo (Option (List XArg))} (miss : s.lookup k = none)
    (run : (read ()).run ((k, none) :: s) = (v, s')) :
    (readBinding k read).run s = (v, (k, v) :: s') := by
  have start : (get : StateM BindingMemo BindingMemo).run s = (s, s) := rfl
  rw [readBinding, ExpansionMemo.run_bind start]
  simp only [miss]
  change (do
    let result ← read ()
    modify fun memo => (k, result) :: memo
    pure result : StateM BindingMemo _).run ((k, none) :: s) = _
  rw [ExpansionMemo.run_bind run]
  rfl

/-- A binding read in both runs: a recorded binding returns its record, and
a fresh one is read with itself on the stack. -/
theorem Twin.read {k : BindingKey} {fa fb : Unit → StateM BindingMemo (Option (List XArg))}
    (inner : k ∉ S → Twin (k :: S) Out (fa ()) (fb ())) :
    Twin S Out (readBinding k fa) (readBinding k fb) := by
  intro s hs
  cases hl : s.lookup k with
  | some v =>
    rw [read_hit hl, read_hit hl]
    exact ⟨rfl, hs, fun xs e => hs.plain k xs (by rw [hl]; exact congrArg some e)⟩
  | none =>
    have fresh : k ∉ S := fun mem => hs.busy k mem hl
    obtain ⟨e, h1, p1⟩ := inner fresh _ (hs.enter k)
    have hb : (fb ()).run ((k, none) :: s) =
        (((fb ()).run ((k, none) :: s)).1, ((fb ()).run ((k, none) :: s)).2) := rfl
    rw [read_miss hl (e.trans hb), read_miss hl hb]
    exact ⟨rfl, h1.pop.push p1, p1⟩

theorem keep_twin {x : XArg} (hx : ∀ q items, x ≠ .raw q items) {a b : StateM BindingMemo (Option (List XArg))}
    (tail : Twin S Out a b) :
    Twin S Out (a >>= fun more => Pure.pure (more.map (x :: ·))) (b >>= fun more => Pure.pure (more.map (x :: ·))) :=
  Twin.next tail fun o ho => Twin.ret _ fun ys e => by
    cases o with
    | none => cases e
    | some zs =>
      cases e
      exact plain_cons hx (ho zs rfl)

end Twins

/-! ## Covered items -/

/-- A written call's arguments are covered in its record. -/
theorem written_call_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {j : Nat}
    {c : Modules.CallW} (hc : (j, c) ∈ sc.d.writtenCalls) :
    ∀ w ∈ c.bare ++ c.targs, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
  intro w hw t ht
  have listed : (some j, w, c.site) ∈ sc.d.writtenTypes :=
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨(j, c), hc, List.mem_map.mpr ⟨w, hw, rfl⟩⟩))
  have mem : (some j, w, c.site) ∈ rawItems sc.d := by
    simp only [rawItems, nonInitializerItems, List.mem_append, listed, true_or]
  exact kept_items fmt h _ _ _ mem t ht

/-- An initializer call's arguments are covered in its record. -/
theorem init_cov (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc)
    {c : Modules.CallW} (hc : c ∈ sc.d.initializerCalls) :
    ∀ w ∈ c.bare, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
  intro w hw t ht
  have mem : ((none : Point), Modules.WTok.name c.callee c.bare.length :: c.bare.flatten, c.site) ∈
      rawItems sc.d :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact kept_items fmt h _ _ _ mem t (List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨w, hw, ht⟩))

/-! ## The three runs -/

/-- `bindingArgsAt` agrees in kept scopes at depths that leave the same
stack in both programs. -/
def BindRuns (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (dQ d : Nat) : Prop :=
  ∀ (S : List BindingKey) (sc : NameScope), Kept pr l3 p m sc →
    ExpansionMemo.Path (onto (read p m).program sc) S dQ → ExpansionMemo.Path sc S d →
    ∀ r b, Reached p m r b →
      Twin S Out (bindingArgsAt dQ (onto (read p m).program sc) r b) (bindingArgsAt d sc r b)

/-- `expandArgsAt` agrees on covered lists, under the same conditions. -/
def ArgRuns (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (dQ d : Nat) : Prop :=
  ∀ (S : List BindingKey) (sc : NameScope), Kept pr l3 p m sc →
    ExpansionMemo.Path (onto (read p m).program sc) S dQ → ExpansionMemo.Path sc S d →
    ∀ pt site (items : List Modules.TyW), (∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) →
      Twin S (ArgsOut p sc) (expandArgsAt dQ (onto (read p m).program sc) pt site items)
        (expandArgsAt d sc pt site items)

/-- `resolveFnsAt` agrees on lists with covered raw arguments, under the
same conditions. -/
def FnRuns (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (dQ d : Nat) : Prop :=
  ∀ (S : List BindingKey) (sc : NameScope), Kept pr l3 p m sc →
    ExpansionMemo.Path (onto (read p m).program sc) S dQ → ExpansionMemo.Path sc S d →
    ∀ pt site fuel (xs : List XArg), RawsCovered p sc xs →
      Twin S Out (resolveFnsAt dQ (onto (read p m).program sc) pt site fuel xs)
        (resolveFnsAt d sc pt site fuel xs)

section Runs

theorem ty_twin (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {S : List BindingKey} {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point)
    (site : Modules.Site) {t : Modules.TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    Twin S (ItemOut p sc)
      (Pure.pure ((elabTy (onto (read p m).program sc) pt site t).map fun a => [XArg.ty a]))
      (Pure.pure ((elabTy sc pt site t).map fun a => [XArg.ty a])) := by
  rw [ty_onto look fmt sp h pt site cov]
  refine Twin.ret _ fun xs e => ?_
  cases hx : elabTy sc pt site t with
  | error => rw [hx] at e; cases e
  | ok a =>
    rw [hx] at e
    cases e
    intro q items mem
    simp at mem

/-- One written argument expands alike once the bindings it can name do. -/
theorem item_twin (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {dQ d : Nat}
    (A : BindRuns pr l3 p m dQ d) {S : List BindingKey} {sc : NameScope}
    (h : Kept pr l3 p m sc) (hQ : ExpansionMemo.Path (onto (read p m).program sc) S dQ)
    (hP : ExpansionMemo.Path sc S d) (pt : Point) (site : Modules.Site) :
    ∀ (t : Modules.TyW), (∀ x ∈ t, TokCov sc.f (p.view sc.f) x) →
      Twin S (ItemOut p sc) (expandItemAt dQ (onto (read p m).program sc) pt site t)
        (expandItemAt d sc pt site t)
  | [], cov => by
    unfold expandItemAt expandItemWith
    exact ty_twin look fmt sp h pt site cov
  | .prim kw :: rest, cov => by
    unfold expandItemAt expandItemWith
    exact ty_twin look fmt sp h pt site cov
  | .run :: rest, cov => by
    unfold expandItemAt expandItemWith
    exact ty_twin look fmt sp h pt site cov
  | .const k :: x :: rest, cov => by
    unfold expandItemAt expandItemWith
    exact ty_twin look fmt sp h pt site cov
  | [.const k], _ => by
    unfold expandItemAt expandItemWith
    try dsimp only
    rw [const_onto look h pt site k]
    refine Twin.ret _ fun xs e => ?_
    cases hx : elabConst sc pt site k with
    | error => rw [hx] at e; cases e
    | ok a =>
      rw [hx] at e
      cases e
      intro q items mem
      simp at mem
  | .fnArg q n a :: rest, cov => by
    have fcov := fnArg_tok (cov _ List.mem_cons_self)
    unfold expandItemAt expandItemWith
    try dsimp only
    simp only [fnArgTarget_onto look fmt sp h fcov pt site]
    cases hf : fnArgumentItems n a rest with
    | none => exact Twin.ret _ fun _ e => by cases e
    | some x =>
      obtain ⟨qualifier, items, tail⟩ := x
      cases tail with
      | cons => exact Twin.ret _ fun _ e => by cases e
      | nil =>
        have icov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := fun w hw t ht =>
          cov t (List.mem_cons_of_mem _ (fnArgument_sub hf w hw t ht))
        have raw : Twin S (ItemOut p sc)
            (if (a == 0) = true then Pure.pure (Except.ok [XArg.raw q items]) else Pure.pure (Except.error none))
            (if (a == 0) = true then Pure.pure (Except.ok [XArg.raw q items]) else Pure.pure (Except.error none)) := by
          by_cases ha : (a == 0) = true
          · simp only [ite_eq_left ha]
            refine Twin.ret _ fun xs e => ?_
            cases e
            intro q' items' mem
            cases List.mem_singleton.mp mem
            exact ⟨fcov, icov⟩
          · simp only [ite_eq_right ha]
            exact Twin.ret _ fun _ e => by cases e
        dsimp only
        cases ht : fnArgTarget sc q pt site qualifier with
        | error => exact raw
        | ok target =>
          cases target with
          | formal k =>
            dsimp only
            by_cases hn : (n != 0) = true
            · simp only [ite_eq_left hn]
              exact Twin.ret _ fun _ e => by cases e
            · simp only [ite_eq_right hn]
              refine Twin.ret _ fun xs e => ?_
              cases e
              intro q' items' mem
              cases List.mem_singleton.mp mem
          | source => exact raw
          | prelude => exact raw
          | member => exact raw
  | .name q k :: rest, cov => by
    have gcov := group_tok (cov _ List.mem_cons_self) pt site
    unfold expandItemAt expandItemWith
    try dsimp only
    simp only [groupTarget_onto look h gcov]
    cases hg : groupTarget sc pt site q with
    | none => exact ty_twin look fmt sp h pt site cov
    | some g =>
      cases g with
      | binding r b =>
        have reach := groupTarget_binding look h gcov hg
        dsimp only
        by_cases hk : (k != 0) = true
        · simp only [ite_eq_left hk]
          exact Twin.ret _ fun _ e => by cases e
        · simp only [ite_eq_right hk]
          refine Twin.next (A S sc h hQ hP r b reach) fun o ho => ?_
          cases o with
          | none => exact Twin.ret _ fun _ e => by cases e
          | some xs =>
            exact Twin.ret _ fun ys e => by
              cases e
              exact (ho xs rfl).cov p sc
      | iface r i =>
        dsimp only
        simp only [introductionOf_onto look h, forwardedArgs_onto look h]
        cases hT : takeItems (rest.length + 1) k rest with
        | none => exact Twin.ret _ fun _ e => by cases e
        | some y =>
          obtain ⟨items, tail⟩ := y
          cases tail with
          | cons => exact Twin.ret _ fun _ e => by cases e
          | nil =>
            dsimp only
            cases hI : introductionOf sc r items with
            | none => exact Twin.ret _ fun _ e => by cases e
            | some z =>
              obtain ⟨gi, g⟩ := z
              exact Twin.ret _ fun xs e => by
                cases e
                exact (plain_forwarded sc gi g).cov p sc

/-- A written list expands alike once the bindings it can name do. -/
theorem args_runs (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {dQ d : Nat}
    (A : BindRuns pr l3 p m dQ d) : ArgRuns pr l3 p m dQ d := by
  intro S sc h hQ hP pt site items cov
  simp only [expandArgsAt_eq]
  refine Twin.next (Twin.each items fun t ht =>
    item_twin look fmt sp A h hQ hP pt site t (cov t ht)) fun rs hrs => ?_
  refine Twin.ret _ fun xs e => ?_
  obtain ⟨gs, hgs, rfl⟩ := Option.map_eq_some_iff.mp e
  exact rawCov_flatten fun g hg => hrs (.ok g) (options_ok hgs g hg) g rfl

/-- The raw function arguments of a list resolve alike once the bindings
and lists they read do. -/
theorem fn_runs (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {dQ d : Nat}
    (A : BindRuns pr l3 p m dQ d) (C : ArgRuns pr l3 p m dQ d) :
    FnRuns pr l3 p m dQ d := by
  intro S sc h hQ hP pt site fuel
  induction fuel with
  | zero =>
    intro xs
    induction xs with
    | nil =>
      intro _
      simp only [resolveFnsAt_nil]
      exact Twin.ret _ fun _ e => by cases e; exact plain_nil
    | cons x rest ih =>
      intro cov
      cases x with
      | raw q items =>
        simp only [resolveFnsAt_cons]
        exact Twin.ret _ fun _ e => by cases e
      | _ =>
        simp only [resolveFnsAt_cons]
        exact keep_twin (fun _ _ e => by cases e) (ih (rawCov_tail cov))
  | succ f ihf =>
    intro xs
    induction xs with
    | nil =>
      intro _
      simp only [resolveFnsAt_nil]
      exact Twin.ret _ fun _ e => by cases e; exact plain_nil
    | cons x rest ih =>
      intro cov
      cases x with
      | raw q items =>
        obtain ⟨qcov, icov⟩ := cov q items List.mem_cons_self
        have rcov : RawsCovered p sc rest := rawCov_tail cov
        simp only [resolveFnsAt_cons, fnArgTarget_onto look fmt sp h qcov pt site, takes_onto]
        cases ht : fnArgTarget sc q pt site with
        | error => exact Twin.ret _ fun _ e => by cases e
        | ok target =>
          dsimp only
          by_cases hc : (!target.takesArguments sc && !items.isEmpty) = true
          · simp only [ite_eq_left hc]
            exact Twin.ret _ fun _ e => by cases e
          · simp only [ite_eq_right hc]
            cases target with
            | member r b j =>
              have hg : fnArgGroup sc q pt site = some (.binding r b) := fnArgTarget_origin ht
              have reach := fnArgGroup_reached look h qcov hg
              refine Twin.next (A S sc h hQ hP r b reach) fun o ho => ?_
              cases o with
              | none => exact Twin.ret _ fun _ e => by cases e
              | some zs =>
                refine Twin.next (P := Out) (Twin.ret (S := S) (P := ArgOut) _ fun y e => member_plain (ho zs rfl) e) fun a ha => ?_
                cases a with
                | none => exact Twin.ret _ fun _ e => by cases e
                | some y =>
                  refine Twin.next (ih rcov) fun mo hmo => ?_
                  cases mo with
                  | none => exact Twin.ret _ fun _ e => by cases e
                  | some more =>
                    exact Twin.ret _ fun ys e => by
                      cases e
                      exact plain_cons (ha y rfl) (hmo more rfl)
            | formal k =>
              refine Twin.next (P := Out) (Twin.ret (S := S) (P := ArgOut) _ fun y e => by
                  cases e
                  intro _ _ e'
                  cases e') fun a ha => ?_
              cases a with
              | none => exact Twin.ret _ fun _ e => by cases e
              | some y =>
                refine Twin.next (ih rcov) fun mo hmo => ?_
                cases mo with
                | none => exact Twin.ret _ fun _ e => by cases e
                | some more =>
                  exact Twin.ret _ fun ys e => by
                    cases e
                    exact plain_cons (ha y rfl) (hmo more rfl)
            | source r' d' =>
              refine Twin.next (C S sc h hQ hP pt site items icov) fun x hx => ?_
              obtain ⟨_ | zs, rejs⟩ := x
              · exact Twin.ret _ fun _ e => by cases e
              · refine Twin.next (ihf zs (hx zs rfl)) fun o ho => ?_
                cases o with
                | none => exact Twin.ret _ fun _ e => by cases e
                | some args =>
                  refine Twin.next (P := Out) (Twin.ret (S := S) (P := ArgOut) _ fun y e => by
                      cases e
                      intro _ _ e'
                      cases e') fun a ha => ?_
                  cases a with
                  | none => exact Twin.ret _ fun _ e => by cases e
                  | some y =>
                    refine Twin.next (ih rcov) fun mo hmo => ?_
                    cases mo with
                    | none => exact Twin.ret _ fun _ e => by cases e
                    | some more =>
                      exact Twin.ret _ fun ys e => by
                        cases e
                        exact plain_cons (ha y rfl) (hmo more rfl)
            | prelude n =>
              refine Twin.next (C S sc h hQ hP pt site items icov) fun x hx => ?_
              obtain ⟨_ | zs, rejs⟩ := x
              · exact Twin.ret _ fun _ e => by cases e
              · refine Twin.next (ihf zs (hx zs rfl)) fun o ho => ?_
                cases o with
                | none => exact Twin.ret _ fun _ e => by cases e
                | some args =>
                  refine Twin.next (P := Out) (Twin.ret (S := S) (P := ArgOut) _ fun y e => by
                      cases e
                      intro _ _ e'
                      cases e') fun a ha => ?_
                  cases a with
                  | none => exact Twin.ret _ fun _ e => by cases e
                  | some y =>
                    refine Twin.next (ih rcov) fun mo hmo => ?_
                    cases mo with
                    | none => exact Twin.ret _ fun _ e => by cases e
                    | some more =>
                      exact Twin.ret _ fun ys e => by
                        cases e
                        exact plain_cons (ha y rfl) (hmo more rfl)
      | _ =>
        simp only [resolveFnsAt_cons]
        exact keep_twin (fun _ _ e => by cases e) (ih (rawCov_tail cov))

/-- A binding's complete list agrees one bound up from its entries'. -/
theorem bind_runs (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {dQ d : Nat}
    (C : ArgRuns pr l3 p m dQ d) (D : FnRuns pr l3 p m dQ d) :
    BindRuns pr l3 p m (dQ + 1) (d + 1) := by
  intro S sc h hQ hP r b reach
  simp only [bindingArgsAt_succ]
  apply Twin.read
  intro fresh
  rw [items_bound look fmt h reach]
  cases loc : Kernel.scopeOf sc r b with
  | none =>
    have locQ : Kernel.scopeOf (onto (read p m).program sc) r b = none := by
      rw [scopeOf_onto h.p_eq reach, loc]
      try rfl
    rw [locQ]
    exact Twin.ret _ fun _ e => by cases e
  | some bsc =>
    have locQ : Kernel.scopeOf (onto (read p m).program sc) r b = some (onto (read p m).program bsc) := by
      rw [scopeOf_onto h.p_eq reach, loc]
      try rfl
    rw [locQ]
    have kb : Kept pr l3 p m bsc := Reached.kept h.prog reach loc
    have pQ := hQ.enter locQ fresh
    have pP := hP.enter loc fresh
    have cov := entry_cov fmt kb
    rw [scope_binding loc] at cov
    have appEq := application_onto look fmt sp kb
    rw [scope_binding loc] at appEq
    cases ((bindingShapes (FullArguments.bound sc.p) sc r b).run []).toOption with
    | none => exact Twin.ret _ fun _ e => by cases e
    | some x =>
    simp only [appEq]
    cases hi : bindingApplication bsc b with
    | none => exact Twin.ret _ fun _ e => by cases e
    | some app =>
      refine Twin.next (C _ bsc kb pQ pP none b.site _ cov) fun x hx => ?_
      obtain ⟨_ | xs, rejs⟩ := x
      · exact Twin.ret _ fun _ e => by cases e
      · refine Twin.next (D _ bsc kb pQ pP none b.site _ xs (hx xs rfl)) fun y hy => ?_
        cases y with
        | none => exact Twin.ret _ fun _ e => by cases e
        | some es =>
          exact Twin.ret _ fun zs e => by
            cases e
            exact plain_append (plain_app hi) (plain_mark r (hy es rfl))

theorem binds_at_zero (dQ : Nat) : BindRuns pr l3 p m dQ 0 :=
  fun _ _ _ _ hP => absurd hP.positive (Nat.lt_irrefl 0)

/-- The three runs agree at every pair of depths. -/
theorem runs (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) :
    ∀ d dQ, BindRuns pr l3 p m dQ d ∧ ArgRuns pr l3 p m dQ d ∧ FnRuns pr l3 p m dQ d := by
  intro d
  induction d with
  | zero =>
    intro dQ
    have A := binds_at_zero (pr := pr) (l3 := l3) (p := p) (m := m) dQ
    have C := args_runs look fmt sp A
    exact ⟨A, C, fn_runs look fmt sp A C⟩
  | succ d ih =>
    intro dQ
    have A : BindRuns pr l3 p m dQ (d + 1) := by
      cases dQ with
      | zero => exact fun _ _ _ hQ => absurd hQ.positive (Nat.lt_irrefl 0)
      | succ dQ => exact bind_runs look fmt sp (ih dQ).2.1 (ih dQ).2.2
    have C := args_runs look fmt sp A
    exact ⟨A, C, fn_runs look fmt sp A C⟩

/-! ## The scopes' expansions -/

/-- A covered list's positions have the same kinds in a kept scope. -/
theorem argumentKinds_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site)
    {items : List Modules.TyW} (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    argumentKinds (onto (read p m).program sc) pt site items = argumentKinds sc pt site items := by
  have pQ : ExpansionMemo.Path (onto (read p m).program sc) []
      (FullArguments.bound (onto (read p m).program sc).p + 1) := ExpansionMemo.Path.start _
  have pP : ExpansionMemo.Path sc [] (FullArguments.bound sc.p + 1) := ExpansionMemo.Path.start _
  have A := (runs look fmt sp (FullArguments.bound sc.p + 1)
    (FullArguments.bound (onto (read p m).program sc).p + 1)).1
  have twin := Twin.each (S := []) (P := fun _ => True)
    (f := fun w => itemKinds (onto (read p m).program sc) pt site w <$>
      expandItemAt (FullArguments.bound (onto (read p m).program sc).p + 1) (onto (read p m).program sc) pt site w)
    (g := fun w => itemKinds sc pt site w <$> expandItemAt (FullArguments.bound sc.p + 1) sc pt site w)
    items fun w hw => by
      simp only [map_eq_pure_bind]
      refine Twin.next (item_twin look fmt sp A h pQ pP pt site w (cov w hw)) fun e _ => ?_
      have same : itemKinds (onto (read p m).program sc) pt site w e = itemKinds sc pt site w e := by
        cases e with
        | ok => rfl
        | error => simp only [itemKinds, shape_onto look fmt h pt site (cov w hw)]
      rw [same]
      exact Twin.ret _ trivial
  exact congrArg (fun r : List (Option (List Kind)) × BindingMemo => (r.1.mapM id).map List.flatten)
    (twin [] Holds.empty).1

/-- A covered written list expands alike, each program from its own bound. -/
theorem expandArgs_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site)
    {items : List Modules.TyW} (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    expandArgs (onto (read p m).program sc) pt site items = expandArgs sc pt site items := by
  have pQ : ExpansionMemo.Path (onto (read p m).program sc) []
      (FullArguments.bound (onto (read p m).program sc).p + 1) := ExpansionMemo.Path.start _
  have pP : ExpansionMemo.Path sc [] (FullArguments.bound sc.p + 1) := ExpansionMemo.Path.start _
  obtain ⟨_, C, _⟩ := runs look fmt sp (FullArguments.bound sc.p + 1)
    (FullArguments.bound (onto (read p m).program sc).p + 1)
  unfold expandArgs
  exact congrArg (fun r => r.1) (C [] sc h pQ pP pt site items cov [] Holds.empty).1

/-- The arguments whose bounds a covered list is judged by are the same in a
kept scope. -/
theorem judgedArgs_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site)
    {items : List Modules.TyW} (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    judgedArgs (onto (read p m).program sc) pt site items = judgedArgs sc pt site items := by
  have each : items.map (judgedItem (onto (read p m).program sc) pt site) =
      items.map (judgedItem sc pt site) := by
    refine List.map_congr_left fun w hw => ?_
    have one : ∀ x ∈ [w], ∀ t ∈ x, TokCov sc.f (p.view sc.f) t := fun x hx t ht => by
      rw [List.mem_singleton.mp hx] at ht
      exact cov w hw t ht
    simp only [judgedItem, expandArgs_onto look fmt sp h pt site one, shape_onto look fmt h pt site (cov w hw)]
  simp only [judgedArgs, expandArgs_onto look fmt sp h pt site cov, each]

/-- A covered written list expands and resolves alike, each program from
its own bound. -/
theorem args_agree (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope}
    (h : Kept pr l3 p m sc) (pt : Point) (site : Modules.Site)
    {items : List Modules.TyW} (cov : ∀ w ∈ items, ∀ t ∈ w, TokCov sc.f (p.view sc.f) t) :
    argumentsAgree (onto (read p m).program sc) sc pt site items := by
  have pQ : ExpansionMemo.Path (onto (read p m).program sc) []
      (FullArguments.bound (onto (read p m).program sc).p + 1) := ExpansionMemo.Path.start _
  have pP : ExpansionMemo.Path sc [] (FullArguments.bound sc.p + 1) := ExpansionMemo.Path.start _
  obtain ⟨_, C, D⟩ := runs look fmt sp (FullArguments.bound sc.p + 1)
    (FullArguments.bound (onto (read p m).program sc).p + 1)
  have expand := C [] sc h pQ pP pt site items cov
  refine And.intro ?_ (And.intro ?_
    (And.intro (read_onto look fmt sp h cov)
      (And.intro (argumentKinds_onto look fmt sp h pt site cov) (judgedArgs_onto look fmt sp h pt site cov))))
  · exact expandArgs_onto look fmt sp h pt site cov
  · have twin : Twin [] Out (resolveFns (onto (read p m).program sc) pt site items)
        (resolveFns sc pt site items) := by
      unfold resolveFns
      refine Twin.next expand fun x hx => ?_
      obtain ⟨_ | xs, rejs⟩ := x
      · exact Twin.ret _ fun _ e => by cases e
      · exact D [] sc h pQ pP pt site _ xs (hx xs rfl)
    exact (twin [] Holds.empty).1

/-- `bindingReads`' second read: the complete list of a kept binding. -/
theorem scopes_args (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) {n : ModId} {f : FileId}
    {d : DeclView} (h : retained p m n f d) :
    (bindingArgsAt (FullArguments.bound (read p m).program + 1) (NameScope.of pr l3 (read p m).program n f d)
      (.decl n d.name) d).run [] =
    (bindingArgsAt (FullArguments.bound p + 1) (NameScope.of pr l3 p n f d) (.decl n d.name) d).run [] := by
  have kb : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
  have pQ : ExpansionMemo.Path (onto (read p m).program (NameScope.of pr l3 p n f d)) []
      (FullArguments.bound (onto (read p m).program (NameScope.of pr l3 p n f d)).p + 1) :=
    ExpansionMemo.Path.start _
  have pP : ExpansionMemo.Path (NameScope.of pr l3 p n f d) []
      (FullArguments.bound (NameScope.of pr l3 p n f d).p + 1) := ExpansionMemo.Path.start _
  exact ((runs look fmt sp _ _).1 [] _ kb pQ pP _ _ (start_reached look h) [] Holds.empty).1

end Runs

/-- FN-3's reads of the module's own and interface declarations, and its
condition 7, agree on the restricted input. -/
theorem expansions (look : Lookups pr l3 p m) (fmt : SourceFormat p) (sp : Supply p m) :
    Expansions pr l3 p m where
  cycles := cycles_onto look fmt
  scopes := fun n f d h => by
    have kb : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, h, rfl⟩
    refine ⟨fun _ => scopes_const look h,
      fun _ => by
        unfold bindingReads
        exact ⟨scopes_items look fmt h, scopes_args look fmt sp h, scopes_position look fmt h⟩,
      scopes_types look fmt sp h, scopes_fields look fmt sp h, fun j c hc => ⟨?_, ?_⟩, fun c hc => ?_⟩
    · exact args_agree look fmt sp kb (some j) c.site
        fun w hw => written_call_cov fmt kb hc w (List.mem_append_right _ hw)
    · exact args_agree look fmt sp kb (some j) c.site
        fun w hw => written_call_cov fmt kb hc w (List.mem_append_left _ hw)
    · exact args_agree look fmt sp kb none c.site (init_cov fmt kb hc)
  shapes := fun n f d h pt w s hx => shape_onto look fmt (sc := NameScope.of pr l3 p n f d)
    ⟨n, f, d, h, rfl⟩ pt s (kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt w s hx)
  suffixes := fun n f d h pt w s hx j => args_onto look fmt (sc := NameScope.of pr l3 p n f d)
    ⟨n, f, d, h, rfl⟩ pt s false 1 fun t ht =>
      kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt w s hx t (List.mem_of_mem_drop ht)

end Kernel.L3.ModuleInput

namespace Kernel

theorem moduleExpansionSources : ModuleExpansionSources :=
  fun _ _ _ _ hc _ hm look => L3.ModuleInput.expansions look hc.source (L3.ModuleInput.supply hc.source hm)

end Kernel
