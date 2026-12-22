import Whitefoot.TypeProof.ExpansionSteps

/-! # Written streams on a module's restricted input

`ExpansionSteps` compares the single lookups and const chains of a kept
declaration. Here the readers that run over written token streams read
alike in both programs: the application a binding supplies
(`bindingShapes`), an elaborated type, the bindings a binding depends on
(FN-3 condition 7) and the callable a function argument selects. Every
token of a kept declaration's streams is covered in its record
(`TokCov`), and a reader passes on only tokens of its input, so the runs
of both programs agree from every memo (`Alike`). -/

namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclRef DeclView Generic)
open BindingProjection (Reader)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-! ## A member path's fallback lookup -/

private theorem registeredOr_module {x y : ModId} (h : Modules.registeredOr p x = .module y) :
    p.isRegistered x = true ∧ y = x := by
  unfold Modules.registeredOr at h
  split at h
  · rename_i reg
    cases h
    exact ⟨reg, rfl⟩
  · cases h

/-- The module a qualified path's prefix names is registered, and its path
ends in the prefix's components. -/
theorem prefix_ends {n : ModId} {f : FileId} {root : Modules.Root} {comps : List String} {x : ModId}
    (h : Modules.prefixModule p n f root comps = .module x) :
    p.isRegistered x = true ∧ ∃ pre, x.path = pre ++ comps := by
  unfold Modules.prefixModule at h
  split at h
  · split at h
    · obtain ⟨reg, rfl⟩ := registeredOr_module h
      exact ⟨reg, _, rfl⟩
    · split at h
      · obtain ⟨reg, rfl⟩ := registeredOr_module h
        exact ⟨reg, [], rfl⟩
      · cases h
  · cases h
  · split at h
    · obtain ⟨reg, rfl⟩ := registeredOr_module h
      exact ⟨reg, [], rfl⟩
    · cases h

/-- A registered module's path holds no TYPEID [MOD-1]. -/
theorem registered_ident (fmt : SourceFormat p) {d : Modules.DirId} {path : List String}
    (h : path ∈ p.registered d) : ∀ s ∈ path, Modules.isTypeId s = false := by
  unfold Modules.Program.registered at h
  split at h
  · split at h
    · simp only [List.mem_singleton] at h
      subst h
      intro s hs
      cases hs
    · exact fmt.modulePaths d path h
  · exact fmt.modulePaths d path h

/-- A member-qualified path's prefix ends in its group's TYPEID, so it
names no registered module and its lookup reads nothing beyond its
record. -/
theorem member_path_reads (fmt : SourceFormat p) {n : ModId} {f : FileId} {q g : Modules.Path}
    (hg : q.memberQualifier? = some g) (Q : Modules.Program) : EntryChange.PathReads Q p n f q := by
  intro x hx
  exfalso
  obtain ⟨reg, pre, hpath⟩ := prefix_ends hx
  have last : (q.comps.dropLast.getLast?.any Modules.isTypeId) = true := by
    unfold Modules.Path.memberQualifier? at hg
    split at hg
    · cases hg
    · split at hg
      · assumption
      · cases hg
  cases hl : q.comps.dropLast.getLast? with
  | none =>
    rw [hl] at last
    cases last
  | some s =>
    rw [hl] at last
    have ts : Modules.isTypeId s = true := last
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    have mem : s ∈ x.path := by
      rw [hpath, hys]
      simp
    unfold Modules.Program.isRegistered at reg
    rw [registered_ident fmt (List.contains_iff_mem.mp reg) s mem] at ts
    cases ts

/-- The lookup of a member-qualified path agrees in a kept scope, whether
its record covers it or not. -/
theorem member_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope} (h : Kept pr l3 p m sc)
    {u : NameUse} {g : Modules.Path} (hg : u.path.memberQualifier? = some g) :
    Kernel.lookup (onto (read p m).program sc) u = Kernel.lookup sc u := by
  obtain ⟨n, f, d, ret, rfl⟩ := h
  exact EntryChange.RecordReads.lookupEq (NameScope.of pr l3 p n f d) (retained_path_reads fmt sp ret)
    (member_path_reads fmt hg _)

/-! ## Runs that agree -/

section Alike
variable {α β : Type}

/-- Two runs that agree from every memo, the first giving a result `P`
holds of. -/
def Alike (P : α → Prop) (a b : ItemElab α) : Prop :=
  ∀ l, a.run l = b.run l ∧ ∀ x l', a.run l = .ok (x, l') → P x

theorem Alike.of_eq {a b : ItemElab α} (h : ∀ l, a.run l = b.run l) : Alike (fun _ => True) a b :=
  fun l => ⟨h l, fun _ _ _ => trivial⟩

theorem Alike.refl (a : ItemElab α) : Alike (fun _ => True) a a := Alike.of_eq fun _ => rfl

theorem Alike.ret {P : α → Prop} (x : α) (hx : P x) : Alike P (pure x) (pure x) := by
  intro l
  refine ⟨rfl, fun y l' h => ?_⟩
  change (Except.ok (x, l) : Except (Option Modules.Rejection) _) = .ok (y, l') at h
  cases h
  exact hx

theorem Alike.fails {P : α → Prop} (e : Option Modules.Rejection) :
    Alike P (throw e : ItemElab α) (throw e) :=
  fun _ => ⟨rfl, fun _ _ h => by cases h⟩

theorem Alike.bind {Q : α → Prop} {P : β → Prop} {a b : ItemElab α} {f g : α → ItemElab β}
    (first : Alike Q a b) (next : ∀ x, Q x → Alike P (f x) (g x)) : Alike P (a >>= f) (b >>= g) := by
  intro l
  obtain ⟨same, post⟩ := first l
  rw [StateT.run_bind, StateT.run_bind, ← same]
  cases ha : a.run l with
  | error e => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok pair =>
    obtain ⟨x, l'⟩ := pair
    exact next x (post x l' ha) l'

theorem Alike.mono {P P' : α → Prop} {a b : ItemElab α} (h : Alike P a b) (imp : ∀ x, P x → P' x) :
    Alike P' a b :=
  fun l => ⟨(h l).1, fun x l' ok => imp x ((h l).2 x l' ok)⟩

theorem Alike.caught {P : α → Prop} {a b : ItemElab α} (h : Alike P a b) :
    Alike P (tryCatch a (fun _ => throw none)) (tryCatch b (fun _ => throw none)) := by
  intro l
  obtain ⟨e, post⟩ := h l
  refine ⟨?_, fun x l' ok => post x l' (BindingProjection.use_ok.mp ok)⟩
  change Except.tryCatch (a.run l) (fun _ => .error none) = Except.tryCatch (b.run l) (fun _ => .error none)
  rw [e]

end Alike

/-! ## Covered tokens -/

/-- A token its record covers: a type or group name, or a function
argument's name. -/
def TokCov (f : FileId) (r : Modules.RecordView) (t : Modules.WTok) : Prop :=
  SourceRecord.tokensCovered f r [t] = true

theorem tokCov_of {f : FileId} {r : Modules.RecordView} {w : Modules.TyW}
    (h : SourceRecord.tokensCovered f r w = true) : ∀ t ∈ w, TokCov f r t := by
  intro t ht
  have e := List.all_eq_true.mp h t ht
  exact List.all_eq_true.mpr fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact e

theorem name_covered {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k : Nat}
    (h : TokCov f r (.name q k)) (pt : Point) (s : Modules.Site) :
    SourceRecord.roleCovered f r (typeNameUse q pt s) = true := by
  have head : SourceRecord.roleCovered f r (typeNameUse q none default) = true :=
    List.all_eq_true.mp h (.name q k) List.mem_cons_self
  exact nominal_covered rfl rfl rfl head

theorem group_tok {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k : Nat}
    (h : TokCov f r (.name q k)) (pt : Point) (s : Modules.Site) :
    SourceRecord.roleCovered f r (groupUse q pt s) = true :=
  nominal_covered rfl rfl rfl (name_covered h none default)

theorem fnArg_tok {f : FileId} {r : Modules.RecordView} {q : Modules.Path} {k a : Nat}
    (h : TokCov f r (.fnArg q k a)) : SourceRecord.roleCovered f r (fnArgNameUse q none default) = true :=
  List.all_eq_true.mp h (.fnArg q k a) List.mem_cons_self

/-- A member path's group, covered as the function argument's name is. -/
theorem member_group {f : FileId} {r : Modules.RecordView} {q g : Modules.Path}
    (hq : q.memberQualifier? = some g)
    (cov : SourceRecord.roleCovered f r (fnArgNameUse q none default) = true) (pt : Point) (s : Modules.Site) :
    SourceRecord.roleCovered f r (groupUse g pt s) = true := by
  have c : SourceRecord.roleCovered f r (groupUse g none default) = true := by
    simpa only [fnArgNameUse, hq] using cov
  exact nominal_covered rfl rfl rfl c

/-- The items `takeItems` takes and the tokens it leaves are tokens of its
input. -/
theorem take_sub : ∀ (fuel n : Nat) (ts : Modules.TyW) {items : List Modules.TyW} {r : Modules.TyW},
    takeItems fuel n ts = some (items, r) → (∀ t ∈ r, t ∈ ts) ∧ ∀ w ∈ items, ∀ t ∈ w, t ∈ ts
  | _, 0, ts, items, r, h => by
    simp only [takeItems, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun t ht => ht, fun w hw => by cases hw⟩
  | 0, _ + 1, _, _, _, h => by simp [takeItems] at h
  | _ + 1, _ + 1, [], _, _, h => by simp [takeItems] at h
  | fuel + 1, n + 1, tok :: rest, items, r, h => by
    simp only [takeItems] at h
    split at h
    · cases h
    · rename_i subs r1 h1
      split at h
      · cases h
      · rename_i more r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, b1⟩ := take_sub fuel _ rest h1
        obtain ⟨a2, b2⟩ := take_sub fuel n r1 h2
        refine ⟨fun t ht => List.mem_cons_of_mem _ (a1 t (a2 t ht)), ?_⟩
        intro w hw t ht
        rcases List.mem_cons.mp hw with rfl | hw
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact List.mem_cons_self
          · obtain ⟨s, hs, hts⟩ := List.mem_flatten.mp ht
            exact List.mem_cons_of_mem _ (b1 s hs t hts)
        · exact List.mem_cons_of_mem _ (a1 t (b2 w hw t ht))

/-- Every stream a kept declaration writes is covered in its record. -/
theorem kept_items (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ pt w s, (pt, w, s) ∈ rawItems sc.d → ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  intro pt w s hx
  exact tokCov_of (List.all_eq_true.mp hp.1.1.1.1.1.1.1.1 _ hx)

private theorem rawIn_mem {pt0 : Point} {s0 : Modules.Site} {pt : Point} {s : Modules.Site}
    {q : Modules.Path} {k a : Nat} {rest : Modules.TyW} : ∀ {w : Modules.TyW},
    (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 w → Modules.WTok.fnArg q k a ∈ w
  | [], h => by simp [rawIn] at h
  | t :: ws, h => by
    cases t with
    | fnArg q' k' a' =>
      have h' : (pt, s, q, k, a, rest) ∈ (pt0, s0, q', k', a', ws) :: rawIn pt0 s0 ws := h
      rcases List.mem_cons.mp h' with e | h'
      · simp only [Prod.mk.injEq] at e
        obtain ⟨_, _, rfl, rfl, rfl, _⟩ := e
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (rawIn_mem h')
    | _ =>
      have h' : (pt, s, q, k, a, rest) ∈ rawIn pt0 s0 ws := h
      exact List.mem_cons_of_mem _ (rawIn_mem h')

/-- A raw function argument of a kept declaration names a covered path. -/
theorem raw_token_covered (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {pt : Point}
    {s : Modules.Site} {q : Modules.Path} {k a : Nat} {rest : Modules.TyW}
    (hx : (pt, s, q, k, a, rest) ∈ rawTokens sc.d) :
    SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true := by
  unfold rawTokens at hx
  obtain ⟨⟨i, pt', s', q', k', a', rest'⟩, hi, e⟩ := List.mem_map.mp hx
  simp only [Prod.mk.injEq] at e
  obtain ⟨_, _, rfl, rfl, rfl, _⟩ := e
  obtain ⟨⟨pt0, w, s0⟩, hw, hin⟩ := List.mem_flatMap.mp (List.of_mem_zip hi).2
  exact fnArg_tok (kept_items fmt h pt0 w s0 hw _ (rawIn_mem hin))

private theorem filterMap_eq {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem append_eq {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) : a ++ b = c ++ d := by
  rw [h1, h2]

private theorem flatMap_eq {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      flatMap_eq fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem namedTy_onto {sc : NameScope} (hp : sc.p = p) (found : Found) (xs : List TArg) :
    namedTy found xs (onto (read p m).program sc) = namedTy found xs sc := by
  simp only [namedTy, onto_d, onto_p, readStd, hp]

/-! ## Elaborated streams and binding applications -/

section Streams
variable (look : Lookups pr l3 p m)
include look

/-- An elaboration of covered tokens in a kept scope reads the same in
both programs once its binding reads do, and leaves only tokens of its
input. -/
theorem elab_onto {ra rb : Reader} {sc : NameScope} (h : Kept pr l3 p m sc)
    (child : ∀ r d, Reached p m r d → Alike (fun _ => True) (ra r d) (rb r d))
    (pt : Point) (s : Modules.Site) :
    ∀ (fuel : Nat) (inside : Bool) (n : Nat) (w : Modules.TyW), (∀ t ∈ w, TokCov sc.f (p.view sc.f) t) →
      Alike (fun res : List TArg × Modules.TyW => ∀ t ∈ res.2, t ∈ w)
        (shapeItems ra (onto (read p m).program sc) pt s inside fuel n w)
        (shapeItems rb sc pt s inside fuel n w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro inside n w _
    cases n
    · exact Alike.ret _ (fun t ht => ht)
    · exact Alike.fails _
  | succ fuel ih =>
    intro inside n w cov
    cases n with
    | zero => exact Alike.ret _ (fun t ht => ht)
    | succ n =>
      cases w with
      | nil => exact Alike.fails _
      | cons tok rest =>
        have cr : ∀ t ∈ rest, TokCov sc.f (p.view sc.f) t := fun t ht => cov t (List.mem_cons_of_mem _ ht)
        have ct : TokCov sc.f (p.view sc.f) tok := cov tok List.mem_cons_self
        rw [shapeItems.eq_def ra, shapeItems.eq_def rb]
        cases tok with
        | const c =>
          dsimp only
          rw [const_onto look h]
          cases elabConst sc pt s c with
          | error e =>
            apply Alike.bind (Q := fun _ => True) (Alike.fails e)
            intro y _
            apply Alike.bind (ih _ _ _ cr)
            rintro ⟨more, r⟩ hx
            exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t ht)
          | ok y =>
            apply Alike.bind (Q := fun _ => True) (Alike.ret y trivial)
            intro y _
            apply Alike.bind (ih _ _ _ cr)
            rintro ⟨more, r⟩ hx
            exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t ht)
        | prim kw =>
          dsimp only
          cases primTy kw with
          | none => exact Alike.fails _
          | some t =>
            apply Alike.bind (ih _ _ _ cr)
            rintro ⟨more, r⟩ hx
            exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t ht)
        | run =>
          dsimp only
          apply Alike.bind (ih _ _ _ cr)
          rintro ⟨es, r⟩ hx
          apply Alike.bind (ih _ _ _ fun t ht => cr t (hx t ht))
          rintro ⟨more, r'⟩ hy
          dsimp only
          split
          · exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t (hy t ht))
          · exact Alike.fails _
        | fnArg q k a =>
          dsimp only
          split
          · rename_i x r1 heq
            have sub := (take_sub _ _ _ heq).1
            split
            · exact Alike.mono (ih _ _ _ fun t ht => cr t (sub t ht)) fun res hres t ht =>
                List.mem_cons_of_mem _ (sub t (hres t ht))
            · exact Alike.fails _
          · exact Alike.fails _
        | name q k =>
          dsimp only
          rw [groupTarget_onto look h (group_tok ct pt s)]
          split
          · rename_i r b hg
            have reach : Reached p m r b := by
              cases inside
              · simp at hg
              · exact groupTarget_binding look h (group_tok ct pt s) (by simpa using hg)
            split
            · exact Alike.fails _
            · apply Alike.bind (child r b reach)
              intro own _
              apply Alike.bind (ih _ _ _ cr)
              rintro ⟨more, r'⟩ hx
              exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t ht)
          · split
            · rename_i items r1 heq
              have sub := (take_sub _ _ _ heq).1
              rw [introductionOf_onto look h]
              split
              · exact Alike.fails _
              · apply Alike.bind (ih _ _ _ fun t ht => cr t (sub t ht))
                rintro ⟨more, r'⟩ hx
                exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (sub t (hx t ht))
            · exact Alike.fails _
          · rw [lookup_onto look h (name_covered ct pt s)]
            split
            · exact Alike.fails _
            · rename_i found hl
              apply Alike.bind (ih _ _ _ cr)
              rintro ⟨as, r⟩ hx
              apply Alike.bind (ih _ _ _ fun t ht => cr t (hx t ht))
              rintro ⟨more, r'⟩ hy
              rw [namedTy_onto h.p_eq]
              exact Alike.ret _ fun t ht => List.mem_cons_of_mem _ (hx t (hy t ht))

theorem supplies_one {sc : NameScope} (h : Kept pr l3 p m sc) {w : Modules.TyW}
    (cov : SourceRecord.tokensCovered sc.f (p.view sc.f) w = true) :
    suppliesFunction (onto (read p m).program sc) w = suppliesFunction sc w := by
  cases w with
  | nil => rfl
  | cons t rest =>
    cases t with
    | name q k =>
      have gc : SourceRecord.roleCovered sc.f (p.view sc.f) (groupUse q none sc.d.site) = true :=
        head_covered cov none sc.d.site
      simp only [suppliesFunction, onto_d, groupTarget_onto look h gc]
    | _ => rfl

theorem supplies_onto {sc : NameScope} (h : Kept pr l3 p m sc) :
    ∀ (args : List Modules.TyW), (∀ w ∈ args, SourceRecord.tokensCovered sc.f (p.view sc.f) w = true) →
      args.any (suppliesFunction (onto (read p m).program sc)) = args.any (suppliesFunction sc)
  | [], _ => rfl
  | w :: ws, cov => by
    simp only [List.any_cons]
    rw [supplies_one look h (cov w List.mem_cons_self),
      supplies_onto h ws fun x hx => cov x (List.mem_cons_of_mem _ hx)]

/-- One step of a binding's application reads the same in both programs
once the bindings it reads do. -/
theorem step_onto (fmt : SourceFormat p) {n : Nat}
    (ih : ∀ {sc : NameScope}, Kept pr l3 p m sc → ∀ r d, Reached p m r d →
      Alike (fun _ => True) (bindingShapes n (onto (read p m).program sc) r d) (bindingShapes n sc r d))
    {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef} {d : DeclView} (reach : Reached p m r d) :
    Alike (fun _ => True) (bindingShapeStep (bindingShapes n) (onto (read p m).program sc) r d)
      (bindingShapeStep (bindingShapes n) sc r d) := by
  unfold bindingShapeStep
  rw [scopeOf_onto h.p_eq reach]
  cases hs : Kernel.scopeOf sc r d with
  | none => exact Alike.fails _
  | some src =>
    have sk := reach.kept h.prog hs
    have sd : src.d = d := (FullArguments.source_key hs).1
    dsimp only [Option.map_some]
    cases hb : d.bindsTo with
    | none => exact Alike.fails _
    | some x =>
      obtain ⟨q, args⟩ := x
      dsimp only
      obtain ⟨tcov, gcov⟩ := kept_args fmt sk (by rw [sd]; exact hb)
      have gc : SourceRecord.roleCovered src.f (p.view src.f) (groupUse q none d.site) = true :=
        nominal_covered rfl rfl rfl gcov
      have flat : ∀ t ∈ args.flatten, TokCov src.f (p.view src.f) t := by
        intro t ht
        obtain ⟨w, hw, htw⟩ := List.mem_flatten.mp ht
        exact tokCov_of (tcov w hw) t htw
      rw [groupTarget_onto look sk gc]
      cases hg : groupTarget src none d.site q with
      | none => exact Alike.fails _
      | some t =>
        cases t with
        | binding _ _ => exact Alike.fails _
        | iface ir i =>
          dsimp only
          have ireach := groupTarget_iface look sk gc hg
          have none_eq : (Option.map (onto (read p m).program) (Kernel.scopeOf src ir i)).isNone =
              (Kernel.scopeOf src ir i).isNone := by
            cases Kernel.scopeOf src ir i <;> rfl
          rw [scopeOf_onto sk.p_eq ireach, none_eq, supplies_onto look sk args tcov]
          split
          · exact Alike.fails _
          · apply Alike.bind (Alike.mono (Alike.caught
              (elab_onto look sk (fun r' d' hr => ih sk r' d' hr) none d.site _ _ _ _ flat)) fun _ _ => trivial)
            intro x _
            exact Alike.refl _

/-- The application a binding supplies reads the same in both programs at
one depth. -/
theorem items_onto (fmt : SourceFormat p) : ∀ (n : Nat) {sc : NameScope}, Kept pr l3 p m sc →
    ∀ r d, Reached p m r d →
      Alike (fun _ => True) (bindingShapes n (onto (read p m).program sc) r d) (bindingShapes n sc r d) := by
  intro n
  induction n with
  | zero => intro sc _ r d _; exact Alike.of_eq fun _ => rfl
  | succ n ih =>
    intro sc h r d reach
    refine Alike.of_eq fun l => ?_
    rw [BindingProjection.execute, BindingProjection.execute]
    cases l.lookup (BindingKey.mk r d) with
    | some xs => rfl
    | none => rw [((step_onto look fmt ih h reach) l).1]

/-- The application a kept binding supplies, each program reading it at
its own bound. -/
theorem items_bound (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef}
    {d : DeclView} (reach : Reached p m r d) :
    (bindingShapes (FullArguments.bound (onto (read p m).program sc).p) (onto (read p m).program sc) r d).run [] =
      (bindingShapes (FullArguments.bound sc.p) sc r d).run [] := by
  have a : (bindingShapes (max (FullArguments.bound (read p m).program) (FullArguments.bound p))
      (onto (read p m).program sc) r d).run [] =
      (bindingShapes (FullArguments.bound (onto (read p m).program sc).p) (onto (read p m).program sc) r d).run [] :=
    ExpansionFuel.items_settle (sc := onto (read p m).program sc) (Nat.le_max_left _ _) r d
      (BindingProjection.empty _)
  have b : (bindingShapes (max (FullArguments.bound (read p m).program) (FullArguments.bound p)) sc r d).run [] =
      (bindingShapes (FullArguments.bound sc.p) sc r d).run [] :=
    ExpansionFuel.items_settle (sc := sc) (by rw [h.p_eq]; exact Nat.le_max_right _ _) r d
      (BindingProjection.empty sc)
  rw [← a, ← b]
  exact ((items_onto look fmt _ h r d reach) []).1

/-- A covered stream elaborates alike, each program reading bindings at
its own bound. -/
theorem args_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    (s : Modules.Site) (inside : Bool) (k : Nat) {ts : Modules.TyW}
    (cov : ∀ t ∈ ts, TokCov sc.f (p.view sc.f) t) :
    shapeArgs (onto (read p m).program sc) pt s inside k ts = shapeArgs sc pt s inside k ts := by
  have a := ExpansionFuel.args_settled (onto (read p m).program sc)
    (n := max (FullArguments.bound (read p m).program) (FullArguments.bound p)) (Nat.le_max_left _ _)
    pt s inside k ts
  have b := ExpansionFuel.args_settled sc
    (n := max (FullArguments.bound (read p m).program) (FullArguments.bound p))
    (by rw [h.p_eq]; exact Nat.le_max_right _ _) pt s inside k ts
  have c := ((elab_onto look h
    (fun r d hr => items_onto look fmt (max (FullArguments.bound (read p m).program) (FullArguments.bound p))
      h r d hr) pt s (ts.length + 1) inside k ts cov) []).1
  unfold shapeArgs
  exact congrArg (Except.map Prod.fst) (a.symm.trans (c.trans b))

theorem ty_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    (s : Modules.Site) {t : Modules.TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    elabTy (onto (read p m).program sc) pt s t = elabTy sc pt s t := by
  unfold elabTy
  rw [args_onto look fmt h pt s false 1 cov]

theorem tyOr_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) (pt : Point)
    {t : Modules.TyW} (cov : ∀ x ∈ t, TokCov sc.f (p.view sc.f) x) :
    elabTy! (onto (read p m).program sc) pt t = elabTy! sc pt t := by
  unfold elabTy!
  rw [ty_onto look fmt h pt default cov]

/-! ## The scopes' types and applications -/

/-- The application of a kept binding, the first read of `bindingReads`. -/
theorem scopes_items (fmt : SourceFormat p) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    (bindingShapes (FullArguments.bound (read p m).program) (NameScope.of pr l3 (read p m).program n f d)
      (.decl n d.name) d).run [] =
    (bindingShapes (FullArguments.bound p) (NameScope.of pr l3 p n f d) (.decl n d.name) d).run [] :=
  items_bound look fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ (start_reached look h)

/-- The types a kept declaration writes. -/
theorem scopes_types (fmt : SourceFormat p) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    ∀ pt w s, (pt, w, s) ∈ rawItems d →
      elabTy (NameScope.of pr l3 (read p m).program n f d) pt s w = elabTy (NameScope.of pr l3 p n f d) pt s w :=
  fun pt w s hx => ty_onto look fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt s
    (kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ pt w s hx)

/-- The fields of a kept declaration. -/
theorem scopes_fields (fmt : SourceFormat p) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) :
    ∀ fl ∈ d.fields, elabTy! (NameScope.of pr l3 (read p m).program n f d) none fl.ty =
      elabTy! (NameScope.of pr l3 p n f d) none fl.ty := by
  intro fl hf
  have mem : ((none : Point), fl.ty, fl.site) ∈ rawItems d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨fl, hf, rfl⟩)))))))))
  exact tyOr_onto look fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ none
    (kept_items fmt (sc := NameScope.of pr l3 p n f d) ⟨n, f, d, h, rfl⟩ _ _ _ mem)

/-! ## Function arguments -/

theorem fnArgGroup_onto {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Modules.Site) :
    fnArgGroup (onto (read p m).program sc) q pt s = fnArgGroup sc q pt s := by
  unfold fnArgGroup
  cases hq : q.memberQualifier? with
  | none => rfl
  | some g => simp only [Option.bind_some, groupTarget_onto look h (member_group hq cov pt s)]

theorem fnArgGroup_reached {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    {pt : Point} {s : Modules.Site} {r : DeclRef} {b : DeclView}
    (hg : fnArgGroup sc q pt s = some (.binding r b)) : Reached p m r b := by
  unfold fnArgGroup at hg
  cases hq : q.memberQualifier? with
  | none => rw [hq] at hg; simp at hg
  | some g =>
    rw [hq, Option.bind_some] at hg
    exact groupTarget_binding look h (member_group hq cov pt s) hg

theorem declared_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef}
    {b : DeclView} (reach : Reached p m r b) :
    declaredBindingInterface (onto (read p m).program sc) r b = declaredBindingInterface sc r b := by
  unfold declaredBindingInterface
  rw [scopeOf_onto h.p_eq reach]
  cases hs : Kernel.scopeOf sc r b with
  | none => rfl
  | some src =>
    have sk := reach.kept h.prog hs
    have sd : src.d = b := (FullArguments.source_key hs).1
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases hb : b.bindsTo with
    | none => rfl
    | some x =>
      obtain ⟨q, args⟩ := x
      have gcov := (kept_args fmt sk (by rw [sd]; exact hb)).2
      have gc : SourceRecord.roleCovered src.f (p.view src.f)
          (groupUse q none (b.sitesAt 0 0 b.site).argument) = true := nominal_covered rfl rfl rfl gcov
      simp only [Option.bind_some, groupTarget_onto look sk gc]

theorem interface_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {r : DeclRef}
    {b : DeclView} (reach : Reached p m r b) :
    bindingInterface (onto (read p m).program sc) r b = bindingInterface sc r b := by
  unfold bindingInterface
  rw [declared_onto look fmt h reach, items_bound look fmt h reach]

/-- The callable a covered function argument selects in a kept scope. A
member path whose group lookup fails falls through to an ordinary lookup
its record need not cover, which `member_onto` compares. -/
theorem fnArgTarget_onto (fmt : SourceFormat p) (sp : Supply p m) {sc : NameScope}
    (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Modules.Site) (qualifier : List Modules.TyW) :
    fnArgTarget (onto (read p m).program sc) q pt s qualifier = fnArgTarget sc q pt s qualifier := by
  have ord : ordinaryFnArgTarget (onto (read p m).program sc) q pt s = ordinaryFnArgTarget sc q pt s := by
    unfold ordinaryFnArgTarget
    rw [fnBinders_onto look h]
    cases hq : q.memberQualifier? with
    | none =>
      have c0 : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q none default) = true := by
        simpa only [fnArgNameUse, hq] using cov
      have c : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgUse q pt s) = true := c0
      rw [lookup_onto look h c]
    | some g => rw [member_onto fmt sp h (u := fnArgUse q pt s) hq]
  unfold fnArgTarget
  rw [fnArgGroup_onto look h cov]
  cases hg : fnArgGroup sc q pt s with
  | none => simp only [ord]
  | some t =>
    cases t with
    | binding r b => simp only [interface_onto look fmt h (fnArgGroup_reached look h cov hg)]
    | iface r i =>
      simp only [fnArgIntroduction, introductions_onto look h, introductionOf_onto look h, fnBinders_onto look h]

/-! ## FN-3 condition 7 -/

theorem memberDep_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) {q : Modules.Path}
    (cov : SourceRecord.roleCovered sc.f (p.view sc.f) (fnArgNameUse q none default) = true)
    (pt : Point) (s : Modules.Site) :
    bindingMemberDependency (onto (read p m).program sc) pt s q = bindingMemberDependency sc pt s q := by
  unfold bindingMemberDependency
  rw [fnArgGroup_onto look h cov]
  cases hg : fnArgGroup sc q pt s with
  | none => rfl
  | some t =>
    cases t with
    | iface _ _ => rfl
    | binding r b =>
      dsimp only
      rw [declared_onto look fmt h (fnArgGroup_reached look h cov hg)]

/-- The bindings a kept binding depends on are the same in both programs. -/
theorem deps_onto (fmt : SourceFormat p) {sc : NameScope} (h : Kept pr l3 p m sc) :
    bindingDeps (onto (read p m).program sc) sc.d = bindingDeps sc sc.d := by
  have hp := kept_paths fmt h
  unfold SourceRecord.paths at hp
  simp only [Bool.and_eq_true] at hp
  have entries := hp.1.1.1.1.1.1.2
  have items := kept_items fmt h
  unfold bindingDeps
  refine append_eq (append_eq ?_ ?_) ?_
  · apply flatMap_eq
    intro w hw
    have wc : ∀ t ∈ w, TokCov sc.f (p.view sc.f) t := by
      cases hb : sc.d.bindsTo with
      | none => rw [hb] at hw; simp at hw
      | some x =>
        obtain ⟨target, args⟩ := x
        rw [hb] at hw
        exact tokCov_of ((kept_args fmt h hb).1 w hw)
    apply filterMap_eq
    intro t ht
    cases t with
    | name q k =>
      cases k with
      | zero =>
        exact congrArg (fun x : Except Miss Found => match x with
            | .ok (.target (.decl r b) _) => if b.kind == Modules.DeclKind.binding then some r else none
            | _ => none) (lookup_onto look h (group_tok (wc _ ht) none sc.d.site))
      | succ => rfl
    | _ => rfl
  · apply flatMap_eq
    intro e he
    have ecov := List.all_eq_true.mp entries e he
    dsimp only
    refine append_eq ?_ ?_
    · rw [memberDep_onto look fmt h ecov none e.site]
    · apply flatMap_eq
      intro w hw
      have mem : ((none : Point), w, e.site) ∈ rawItems sc.d :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)))
      have wc := items _ _ _ mem
      apply filterMap_eq
      intro t ht
      cases t with
      | name q k =>
        cases k with
        | zero =>
          exact congrArg (fun x : Except Miss Found => match x with
              | .ok (.target (.decl r b) _) => if b.kind == Modules.DeclKind.binding then some r else none
              | _ => none) (lookup_onto look h (group_tok (wc _ ht) none e.site))
        | succ => rfl
      | _ => rfl
  · apply filterMap_eq
    rintro ⟨pt, s, q, k, a, rest⟩ hx
    dsimp only
    rw [memberDep_onto look fmt h (raw_token_covered fmt h hx) pt s]

end Streams

/-- What binding cycles read of a row: its module, its declaration and
the bindings it depends on. -/
private def triple (x : NameScope × DeclView) : ModId × DeclView × List DeclRef :=
  (x.1.m, x.2, bindingDeps x.1 x.2)

private def depsOf (ts : List (ModId × DeclView × List DeclRef)) (r : DeclRef) : List DeclRef :=
  ((ts.find? fun t => t.2.1.kind == .binding && DeclRef.decl t.1 t.2.1.name == r).map fun t => t.2.2).getD []

private def cyclesOf (ts : List (ModId × DeclView × List DeclRef)) : List Staged :=
  ts.filterMap fun t =>
    let succ := (depsOf ts (DeclRef.decl t.1 t.2.1.name)).eraseDups
    if t.2.1.kind == .binding then
      (bindingCycle (depsOf ts) (DeclRef.decl t.1 t.2.1.name) (ts.length + 1) (succ.map ([·])) succ).map
        fun cycle => (Modules.Stage.semantic, condRej "FN-3" 7 t.2.1.site (cycle.map (·.name)))
    else none

private theorem cycles_triples (L : List (NameScope × DeclView)) :
    bindingCycles L = cyclesOf (L.map triple) := by
  unfold cyclesOf depsOf
  simp only [List.filterMap_map, List.find?_map, Option.map_map, List.length_map]
  rfl

/-- Binding cycles of a program's module, by its rows' triples. -/
private theorem faults_triples (q : Modules.Program) :
    bindingCycleFaults pr l3 q m =
      cyclesOf ((moduleDecls q m).map fun x => triple (NameScope.of pr l3 q m x.1 x.2, x.2)) := by
  unfold bindingCycleFaults
  rw [cycles_triples, List.map_map]
  try rfl

/-- A module's rows read the same triples in a program `q` whose rows and
binding dependencies agree with the original's. -/
private theorem triples_of {q : Modules.Program} (own : moduleDecls q m = moduleDecls p m)
    (deps : ∀ x ∈ moduleDecls p m, bindingDeps (onto q (NameScope.of pr l3 p m x.1 x.2)) x.2 =
      bindingDeps (NameScope.of pr l3 p m x.1 x.2) x.2) :
    ((moduleDecls q m).map fun x => triple (NameScope.of pr l3 q m x.1 x.2, x.2)) =
      (moduleDecls p m).map fun x => triple (NameScope.of pr l3 p m x.1 x.2, x.2) :=
  Eq.trans (congrArg (List.map fun x : FileId × DeclView => triple (NameScope.of pr l3 q m x.1 x.2, x.2)) own)
    (List.map_congr_left fun x hx => congrArg (fun ds => (m, x.2, ds)) (deps x hx))

/-- FN-3 condition 7's reports of the module itself, the `cycles` field
of `Expansions`. -/
theorem cycles_onto (look : Lookups pr l3 p m) (fmt : SourceFormat p) :
    bindingCycleFaults pr l3 (read p m).program m = bindingCycleFaults pr l3 p m := by
  have deps : ∀ x ∈ moduleDecls p m,
      bindingDeps (onto (read p m).program (NameScope.of pr l3 p m x.1 x.2)) x.2 =
        bindingDeps (NameScope.of pr l3 p m x.1 x.2) x.2 := fun x hx =>
    deps_onto look fmt (sc := NameScope.of pr l3 p m x.1 x.2) ⟨m, x.1, x.2, .inl ⟨rfl, hx⟩, rfl⟩
  exact (faults_triples _).trans ((congrArg cyclesOf (triples_of look.own deps)).trans (faults_triples _).symm)

end Kernel.L3.ModuleInput
