module

public import Whitefoot.OwnProofs.Cover
public import Whitefoot.StampedRow

/-!
# Part L4, block F, part 4 (#1148): what a call selects for its callee

`CallAliasing` covers each write a callee makes, for the duration of its
call, by a place the call's written paths select in the store its calling
row leaves. The call binds each reference parameter's entry binding to the
reference its argument's place selects there (`argsMatch`,
`entryArgsMatch`). It records the declaration's substituted writes
(`writesFromRows`). Each callee write is covered by a recorded path
at the same argument position (`call_selects`), including in the machine
the call step leaves (`entry_places_selected`). Where every place a frame's
`writes` entries select lies under a place selected at the call, the frame's
step writes to a binding of another activation only under such a place
(`writes_under_call`). A write rooted at an object's state is not among
these (`OutsideActivation`). `Aliasing.lean` follows these selections through
the call's duration, self transfers included.
-/

@[expose] public section


namespace Kernel

/-! ## A row path's steps read no store -/

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}

omit [DecidableEq Ty] in
private theorem fold_none (f : Sel → StepR Ty → Option Sel) :
    ∀ steps : List (StepR Ty), steps.foldl (fun acc s => acc.bind fun x => f x s) none = none
  | [] => rfl
  | _ :: rest => fold_none f rest

omit [DecidableEq Ty] in
/-- A formation's steps select what `selStep`'s do where they succeed. -/
private theorem fold_formation :
    ∀ (steps : List (StepR Ty)) (o : Option Sel) (sel : Sel),
      steps.foldl (fun acc s => acc.bind fun x => formationStep tc val st x s) o = some sel →
      steps.foldl (ovStep tc val st) o = some sel
  | [], _, _, h => h
  | s :: rest, none, sel, h => absurd ((fold_none _ (s :: rest)).symm.trans h) (by simp)
  | s :: rest, some x, sel, h => by
    cases hf : formationStep tc val st x s with
    | none =>
      have h' : rest.foldl (fun acc s => acc.bind fun x => formationStep tc val st x s) none = some sel := by
        simpa [hf] using h
      exact absurd ((fold_none _ rest).symm.trans h') (by simp)
    | some y =>
      have hy : selStep tc val st x s = some y := by
        unfold formationStep at hf
        split at hf
        · exact hf
        · cases hf
      have h' : rest.foldl (fun acc s => acc.bind fun x => formationStep tc val st x s) (some y) =
          some sel := by
        simpa [hf] using h
      show rest.foldl (ovStep tc val st) (selStep tc val st x s) = some sel
      rw [hy]
      exact fold_formation rest (some y) sel h'

omit [DecidableEq Ty] in
/-- A reference formation that succeeds, a reference argument's included,
selects what its place selects. -/
theorem concretize_of_resolveFormation {c : Ctx Ty} {p : RPlace Ty} {sel : Sel}
    (h : resolveFormation c val st act [] p = some sel) : concretize c.tc val st act p = some sel := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam | constant | state => exact fold_formation steps _ sel h
  | binding x =>
    cases steps with
    | nil => exact h
    | cons step rest =>
      cases step
      case deref =>
        simp only [resolveFormation, resolvePlaceWith, List.lookup] at h
        split at h
        · change rest.foldl (ovStep c.tc val st) (selStep c.tc val st (.one ⟨.binding act x, []⟩) .deref) =
            some sel
          rw [selStep, Store.get?_root]
          cases hv : st.root? (.binding act x) with
          | none =>
            rw [hv] at h
            exact absurd ((fold_none _ rest).symm.trans h) (by simp)
          | some held =>
            rw [hv] at h
            cases held with
            | owned => exact absurd ((fold_none _ rest).symm.trans h) (by simp)
            | ref q => exact fold_formation rest _ sel h
            | range b es => exact fold_formation rest _ sel h
        · exact fold_formation _ _ sel h
      all_goals exact fold_formation _ _ sel h

end

/-! ## What a call binds -/

/-- A held reference that is the selection `sel` holds it. -/
theorem Held.sel?_of_selects {h : Held} {sel : Sel} (hs : h.selects sel = true) : h.sel? = some sel := by
  cases h <;> cases sel <;> simp_all [Held.selects, Held.sel?]

/-- Two held values that are the same reference hold the same selection. -/
theorem Held.sel?_of_sameRef {a b : Held} (h : a.sameRef b = true) : a.sel? = b.sel? := by
  cases a <;> cases b <;> simp_all [Held.sameRef, Held.targets, Held.base, Held.sel?]

theorem Held.targets_of_sameRef {a b : Held} (h : a.sameRef b = true) : a.targets = b.targets := by
  simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem Held.base_of_sameRef {a b : Held} (h : a.sameRef b = true) : a.base = b.base := by
  simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- What a value is the same reference as is a reference. -/
theorem Held.isSome_of_sameRef {a b : Held} (h : a.sameRef b = true) : b.targets.isSome = true := by
  simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.2]
  exact h.1.1.2

theorem bind_fold_other {act : ActId} {x : String} :
    ∀ (args : List (String × Held)) (s : Store), x ∉ args.map Prod.fst →
      (args.foldl (fun s nv => s.setRoot (.binding act nv.1) (some nv.2)) s).root? (.binding act x) =
        s.root? (.binding act x)
  | [], _, _ => rfl
  | (n, v) :: args, s, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [List.foldl_cons]
    rw [bind_fold_other args _ hx.2]
    exact Store.root?_setRoot_other _ _ (fun he => hx.1 (Root.binding.inj he).2)

/-- Where a call binds distinct names, each binding of the activation it
begins holds the value the call passes under its name. -/
theorem bindArgs_root {store : Store} {act : ActId} {args : List (String × Held)}
    (hn : (args.map Prod.fst).Nodup) {x : String} {h : Held} (hm : (x, h) ∈ args) :
    (bindArgs store act args).root? (.binding act x) = some h := by
  have key : ∀ (xs : List (String × Held)) (s : Store), (xs.map Prod.fst).Nodup → (x, h) ∈ xs →
      (xs.foldl (fun s nv => s.setRoot (.binding act nv.1) (some nv.2)) s).root? (.binding act x) =
        some h := by
    intro xs
    induction xs with
    | nil => intro _ _ hm; cases hm
    | cons a xs ih =>
      intro s hn hm
      obtain ⟨n, v⟩ := a
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [bind_fold_other xs _ hn.1]
        exact Store.root?_setRoot_self _ _ _
      · exact ih _ hn.2 hm
  exact key args _ hn hm

private theorem drop_names {α : Type} {ys : List String} :
    ∀ (xs : List String) (args : List (String × α)), args.map Prod.fst = xs ++ ys →
      (args.drop xs.length).map Prod.fst = ys
  | [], args, h => by simpa using h
  | _ :: _, [], h => by simp at h
  | _ :: xs, _ :: args, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    exact drop_names xs args h.2

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- The event of a node that calls a function and resumes after it: a call
that is not a self-tail transfer, or an atomic update. -/
theorem Ev.callee_some {e : Ev Ty} {f : Nat} {ws : List (RPlace Ty)} (h : e.callee = some (f, ws)) :
    (∃ args d, e = .call f args ws d false) ∨ (∃ p args, e = .update p f args ws) := by
  cases e
  case call g args ws' d tail =>
    cases tail
    · simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨args, d, rfl⟩
    · simp [Ev.callee] at h
  case update p g args ws' =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨p, args, rfl⟩
  all_goals simp [Ev.callee] at h

/-- A reference an argument list binds at position `i` is what the
argument's place selects at the call, and one of the place's locations holds
it [REF-1, REF-4]. -/
theorem argsMatch_ref {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty}
    {tys : List Ty} {as : List (Arg Ty)} {hs : List Held}
    (hm : argsMatch c val store act sa tys as hs = true) {i : Nat} {h : Held}
    (hi : hs[i]? = some h) (ht : h.targets.isSome = true) :
    ∃ p sel, as[i]? = some (.ref p) ∧ resolveFormation c val store act [] p = some sel ∧
      h.selects sel = true ∧ ∃ ts, h.targets = some ts ∧
        ∃ l ∈ resolve sa p, argLocHolds c.tc val store act l ts h.base = true := by
  induction as generalizing tys hs i with
  | nil => cases tys <;> cases hs <;> simp [argsMatch] at hm hi
  | cons arg as ih =>
    cases tys with
    | nil => cases arg <;> cases hs <;> simp [argsMatch] at hm
    | cons ty tys =>
      cases hs with
      | nil => simp at hi
      | cons x xs =>
        cases arg with
        | own o =>
          have ⟨owned, rest⟩ := Bool.and_eq_true_iff.mp hm
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            cases x <;> simp [Held.targets] at owned ht
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi ⊢
            exact ih rest hi
        | ref p =>
          have ⟨checks, rest⟩ := Bool.and_eq_true_iff.mp hm
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            have hsel := (Bool.and_eq_true_iff.mp checks).2
            have hloc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
              (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1).1).2
            obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp ht
            simp only [hts] at hloc
            cases hr : resolveFormation c val store act [] p with
            | none =>
              rw [hr] at hsel
              simp at hsel
            | some sel =>
              rw [hr] at hsel
              exact ⟨p, sel, by simp, hr, by simpa using (Bool.and_eq_true_iff.mp hsel).1, ts, hts,
                List.any_eq_true.mp hloc⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi ⊢
            exact ih rest hi

omit [DecidableEq Ty] in
/-- The value a call binds to a reference parameter's entry binding is the
same reference as the value it binds to the parameter (`entryArgsMatch`),
over the parameters `ps`, their values `A` and the entry bindings `E`. -/
private theorem entry_sameRef {g : (String × Ty × BindMode) × (String × Held) → Option Held}
    {sr : Held × Held → Bool} :
    ∀ (ps : List (String × Ty × BindMode)) (A E : List (String × Held)), ps.length ≤ A.length →
      E.map Prod.fst = (ps.filter fun p => p.2.2 == .ref).map (fun p => entryName p.1) →
      ((E.map fun a => a.2).zip ((ps.zip A).filterMap g)).all sr = true →
      (∀ p y h, p.2.2 = .ref → g (p, (y, h)) = some h) → (∀ p y h, p.2.2 ≠ .ref → g (p, (y, h)) = none) →
      (∀ a b, sr (a, b) = a.sameRef b) →
      ∀ (k : Nat) (x : String) (t : Ty), ps[k]? = some (x, t, .ref) →
        ∃ y hk he, A[k]? = some (y, hk) ∧ (entryName x, he) ∈ E ∧ he.sameRef hk = true := by
  intro ps
  induction ps with
  | nil =>
    intro A E _ _ _ _ _ _ k x t hp
    simp at hp
  | cons p ps ih =>
    intro A E hlen hn hall gRef gOwn hsr k x t hp
    cases A with
    | nil => simp at hlen
    | cons a A =>
      obtain ⟨y₀, h₀⟩ := a
      have hlen' : ps.length ≤ A.length := by simp only [List.length_cons] at hlen; omega
      by_cases hr : p.2.2 = .ref
      · have hf : (p :: ps).filter (fun p => p.2.2 == .ref) = p :: ps.filter (fun p => p.2.2 == .ref) := by
          simp [hr]
        rw [hf, List.map_cons] at hn
        cases E with
        | nil => simp at hn
        | cons e E =>
          obtain ⟨en, he⟩ := e
          simp only [List.map_cons, List.cons.injEq] at hn
          obtain ⟨hen, hn⟩ := hn
          have hall' : sr (he, h₀) = true ∧ ((E.map fun a => a.2).zip ((ps.zip A).filterMap g)).all sr = true := by
            simpa [List.zip_cons_cons, List.filterMap_cons, gRef p y₀ h₀ hr] using hall
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
            subst hp
            have hs := hall'.1
            rw [hsr] at hs
            refine ⟨y₀, h₀, he, by simp, ?_, hs⟩
            rw [hen]
            exact List.mem_cons_self
          | succ k =>
            simp only [List.getElem?_cons_succ] at hp
            obtain ⟨y, hk, he', hA, hm, hs⟩ := ih A E hlen' hn hall'.2 gRef gOwn hsr k x t hp
            exact ⟨y, hk, he', by simpa using hA, List.mem_cons_of_mem _ hm, hs⟩
      · have hf : (p :: ps).filter (fun p => p.2.2 == .ref) = ps.filter (fun p => p.2.2 == .ref) := by
          simp [hr]
        rw [hf] at hn
        have hall' : ((E.map fun a => a.2).zip ((ps.zip A).filterMap g)).all sr = true := by
          simpa [List.zip_cons_cons, List.filterMap_cons, gOwn p y₀ h₀ hr] using hall
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          exact absurd rfl hr
        | succ k =>
          simp only [List.getElem?_cons_succ] at hp
          obtain ⟨y, hk, he', hA, hm, hs⟩ := ih A E hlen' hn hall' gRef gOwn hsr k x t hp
          exact ⟨y, hk, he', by simpa using hA, hm, hs⟩

omit [DecidableEq Ty] in
/-- A substituted entry of a callee's row is in the call's substituted row. -/
theorem substRow_mem {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty} {x : String}
    {t : Ty} {mode : BindMode} {r : RowEntry} (ha : args[i]? = some (.ref p))
    (hp : cb.params[i + off]? = some (x, t, mode)) (hr : r ∈ cb.row) (hx : r.path.param = x) :
    (i, r.cat, r.path.subst p) ∈ substRow cb args off := by
  unfold substRow
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp ha
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [ha, hp]
  exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hx]⟩, rfl⟩

omit [DecidableEq Ty] in
private theorem subst_origin {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat} {p : RPlace Ty}
    (mem : (i, .writes, p) ∈ substRow cb args off) :
    ∃ a path, args[i]? = some (.ref a) ∧ p = RowPath.subst path a := by
  unfold substRow at mem
  obtain ⟨j, _, hit⟩ := List.mem_flatMap.mp mem
  split at hit
  · obtain ⟨r, _, eq⟩ := List.mem_map.mp hit
    have pos : j = i := congrArg Prod.fst eq
    subst i
    refine ⟨_, r.path, ?_, (congrArg (fun t => t.2.2) eq).symm⟩
    assumption
  · cases hit

omit [DecidableEq Ty] in
theorem write_operand {prog : OwnProgram Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    {sub : List (Nat × RowCat × RPlace Ty)} {i : Nat} {p : RPlace Ty}
    (called : e.calledRow prog = some (sub, ws)) (mem : (i, .writes, p) ∈ sub) :
    ∃ a ∈ e.places, a.root = p.root ∧ a.steps.flatMap StepR.syms = p.steps.flatMap StepR.syms := by
  have origin : ∃ a ∈ e.places, ∃ r : RowPath, p = r.subst a := by
    cases e with
    | call =>
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp called
      cases eq
      obtain ⟨a, r, ha, hp⟩ := subst_origin mem
      exact ⟨a, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? ha, rfl⟩), r, hp⟩
    | update =>
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp called
      cases eq
      obtain ⟨a, r, ha, hp⟩ := subst_origin mem
      exact ⟨a, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? ha, rfl⟩), r, hp⟩
    | _ => cases called
  obtain ⟨a, ha, r, rfl⟩ := origin
  have none : ∀ xs : List RowStep, (xs.map (RowStep.toStepR (Ty := Ty))).flatMap StepR.syms = [] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.flatMap_cons, ih]
      cases x <;> rfl
  exact ⟨a, ha, rfl, by simp only [RowPath.subst, RPlace.extend, List.flatMap_append, none, List.append_nil]⟩

omit [DecidableEq Ty] in
private theorem steps_prefix {xs ys : List RowStep}
    (pre : xs.map (RowStep.toStepR (Ty := Ty)) <+: ys.map RowStep.toStepR) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    cases ys with
    | nil => simp at pre
    | cons y ys =>
      obtain ⟨eq, rest⟩ := List.cons_prefix_cons.mp pre
      refine List.cons_prefix_cons.mpr ⟨?_, ih rest⟩
      cases x <;> cases y <;> simp [RowStep.toStepR] at eq ⊢ <;> exact eq

/-- The recorded write has the same argument number as the implementation
write, even when two arguments happen to designate the same place. At a direct
call it is that write. -/
theorem writes_of_rows {prog : OwnProgram Ty} (hw : writesFromRows prog = true) {b : Body Ty}
    {node : Node Ty} {e : Ev Ty} (hb : b ∈ prog) (hn : node ∈ b.nodes) (he : e ∈ node.evs)
    {sub : List (Nat × RowCat × RPlace Ty)} {ws : List (RPlace Ty)} (hc : e.calledRow prog = some (sub, ws))
    {i : Nat} {p : RPlace Ty} (hp : (i, .writes, p) ∈ sub) :
    ∃ row q, e.declaredEffects prog node.formalRow = some row ∧ (i, .writes, q) ∈ row ∧
      q ∈ ws ∧ q.root = p.root ∧ q.steps <+: p.steps ∧ (node.formalRow = none → q = p) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hw b hb) node hn) e he
  rw [hc] at h
  obtain ⟨row, found, ok⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨both, cover⟩ := Bool.and_eq_true_iff.mp ok
  have listed : ∀ q, (i, .writes, q) ∈ row → q ∈ ws := fun q mem =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp both).2 q
      (List.mem_filterMap.mpr ⟨(i, .writes, q), mem, by simp⟩))
  by_cases direct : node.formalRow = none
  · have same : row = sub := by
      rw [direct] at found
      exact Option.some.inj (found.symm.trans (Ev.declared_direct hc))
    have mem : (i, .writes, p) ∈ row := same ▸ hp
    exact ⟨row, p, found, mem, listed p mem, rfl, List.prefix_rfl, fun _ => rfl⟩
  unfold writesCoveredBy at cover
  have hit := List.all_eq_true.mp cover (i, .writes, p) hp
  simp only [bne_self_eq_false, Bool.false_or] at hit
  obtain ⟨⟨j, cat, q⟩, mem, fits⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at fits
  obtain ⟨⟨⟨ij, written⟩, root⟩, pre⟩ := fits
  subst j cat
  exact ⟨row, q, found, mem, listed q mem, root, pre, fun none_ => (direct none_).elim⟩

omit [DecidableEq Ty] in
theorem shared_operand {args : List (Arg Ty)} {off i : Nat} {p q : RPlace Ty}
    {r : RowPath} {d : Body Ty} (arg : args[i]? = some (.ref p))
    (mem : (i, .writes, q) ∈ substRow d args off)
    (pre : q.steps <+: (r.subst p).steps) :
    ∃ t : RowPath, q = t.subst p ∧ t.steps <+: r.steps := by
  obtain ⟨a, t, atArg, rfl⟩ := subst_origin mem
  cases Option.some.inj (atArg.symm.trans arg)
  exact ⟨t, rfl, steps_prefix (Ty := Ty) ((List.prefix_append_right_inj p.steps).mp pre)⟩

/-- A realized call or update enters its callee's entry node and binds its
callee's names (`controlMatches`). -/
theorem call_control {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {a : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId}
    {entry resume : P} {args : List (String × Held)} {dests : List Place} {e : Ev Ty} {f : Nat}
    {ws : List (RPlace Ty)} (hl : evs.getLast? = some e) (he : e.callee = some (f, ws))
    (hc : controlMatches c fn prog nodeOf val a evs store act (.call entry args dests resume) = true) :
    nodeOf entry = some (f, 0) ∧ args.map Prod.fst = ((prog[f]?).map Body.boundNames).getD [] := by
  unfold controlMatches at hc
  generalize nodeReleases c a evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  simp only [Bool.and_eq_true] at hc
  have hk := hc.2
  rcases Ev.callee_some he with ⟨eargs, d, rfl⟩ | ⟨p, eargs, rfl⟩
  · simp only [hl, Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨hk.1.1.1, hk.1.1.2⟩
  · simp only [hl, Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨hk.1.1.1, hk.1.1.2⟩

/-- The event passes `args` to the body `cb`, from its parameter `off` on. -/
def PassesArgs (prog : OwnProgram Ty) (e : Ev Ty) (cb : Body Ty) (args : List (Arg Ty)) (off : Nat) : Prop :=
  (∃ f ws dest tail, e = .call f args ws dest tail ∧ off = 0 ∧ prog[f]? = some cb) ∨
    ∃ q f ws, e = .update q f args ws ∧ off = 1 ∧ prog[f]? = some cb

omit [DecidableEq Ty] in
/-- An argument for a parameter the callee's row writes crosses no measure
[TYPE-2]. -/
theorem PassesArgs.noMeasure {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat}
    {a : AState Ty} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode}
    (h : PassesArgs prog e cb args off) (clean : writesMeasure prog a e = false) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) (written : cb.writesParam x = true) :
    (resolve a p).any Loc.throughMeasure = false := by
  have idx : i < args.length := (List.getElem?_eq_some_iff.mp actual).1
  cases through : (resolve a p).any Loc.throughMeasure with
  | false => rfl
  | true =>
    exfalso
    rcases h with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩
    · simp only [Nat.add_zero] at param
      simp only [writesMeasure, List.any_eq_false, List.mem_range] at clean
      have here := clean i idx
      simp [actual, body, param, written, through] at here
    · simp only [writesMeasure, Bool.or_eq_false_iff] at clean
      have here := List.any_eq_false.mp clean.2 i (List.mem_range.mpr idx)
      simp [actual, body, param, written, through] at here

omit [DecidableEq Ty] in
/-- `noMeasure` at one location of the argument. -/
theorem PassesArgs.noMeasure_at {prog : OwnProgram Ty} {e : Ev Ty} {cb : Body Ty} {args : List (Arg Ty)} {off i : Nat}
    {a : AState Ty} {p : RPlace Ty} {x : String} {t : Ty} {mode : BindMode} {l : Loc Ty}
    (h : PassesArgs prog e cb args off) (clean : writesMeasure prog a e = false) (actual : args[i]? = some (.ref p))
    (param : cb.params[i + off]? = some (x, t, mode)) (written : cb.writesParam x = true)
    (mem : l ∈ resolve a p) : l.throughMeasure = false :=
  Bool.eq_false_iff.mpr (List.any_eq_false.mp (h.noMeasure clean actual param written) l mem)

/-- Where a call's arguments match its event's and its entry copies are paired,
the reference parameter at position `k` takes a reference to what its argument's
place selects, and its entry binding the same reference. -/
private theorem passed_param {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty}
    {args : List (String × Held)} {eargs : List (Arg Ty)} {cb : Body Ty}
    (hnames : args.map Prod.fst = cb.boundNames)
    (hargs : argsMatch c val store act sa (cb.params.map (·.2.1)) eargs
      ((args.take cb.params.length).map (·.2)) = true)
    (hent : entriesPaired cb args = true) {k : Nat} {x : String} {t : Ty}
    (hk : cb.params[k]? = some (x, t, .ref)) :
    ∃ h p sel, (entryName x, h) ∈ args ∧ h.sel? = some sel ∧ resolveFormation c val store act [] p = some sel ∧
      eargs[k]? = some (.ref p) ∧ ∃ ts, h.targets = some ts ∧
        ∃ l ∈ resolve sa p, argLocHolds c.tc val store act l ts h.base = true := by
  have hnames' := hnames
  unfold Body.boundNames at hnames'
  have hE := drop_names _ _ hnames'
  rw [List.length_map] at hE
  have hlen : cb.params.length ≤ args.length := by
    have := congrArg List.length hnames'
    simp only [List.length_map, List.length_append] at this
    omega
  have hA : (args.take cb.params.length).length = cb.params.length := by
    rw [List.length_take, Nat.min_eq_left hlen]
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hent
  obtain ⟨y, hk', h, hAk, hmem, hsame⟩ := entry_sameRef cb.params (args.take cb.params.length)
    (args.drop cb.params.length) (by omega) hE hall (by intro p y h hp; simp [hp])
    (by intro p y h hp; simp [hp]) (by intro a b; rfl) k x t hk
  obtain ⟨p, sel, hea, hres, hsel, ts, hts, loc⟩ := argsMatch_ref hargs (i := k)
    (by rw [List.getElem?_map, hAk] <;> rfl) (Held.isSome_of_sameRef hsame)
  exact ⟨h, p, sel, List.mem_of_mem_drop hmem, by rw [Held.sel?_of_sameRef hsame]; exact Held.sel?_of_selects hsel,
    hres, hea, ts, (Held.targets_of_sameRef hsame).trans hts, by rw [Held.base_of_sameRef hsame]; exact loc⟩

/-- At a realized call or update of callee `cb`, the reference parameter at
position `k` of `cb` takes at its entry binding a reference to what its
argument's place `p` selects in the store the row leaves, one of the
locations of `p` before the event holds it, and the call substitutes `p` into
the parameter's row entries (`callArgsMatch`). -/
private theorem ref_param_arg {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation} {store : Store}
    {act : ActId} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {e : Ev Ty} {f : Nat} {ws : List (RPlace Ty)}
    {cb : Body Ty} (hl : evs.getLast? = some e) (he : e.callee = some (f, ws)) (hcb : prog[f]? = some cb)
    (hnames : args.map Prod.fst = cb.boundNames)
    (hm : callArgsMatch c prog val store act st0 evs rows (.call entry args dests resume) = true)
    {k : Nat} {x : String} {t : Ty} (hk : cb.params[k]? = some (x, t, .ref)) :
    ∃ h p sel sub, (entryName x, h) ∈ args ∧ h.sel? = some sel ∧
      resolveFormation c val store act [] p = some sel ∧ e.calledRow prog = some (sub, ws) ∧
      (∀ r ∈ cb.row, r.path.param = x → ∃ i, (i, r.cat, r.path.subst p) ∈ sub) ∧ p ∈ e.refArgs ∧
      (∃ as off i, PassesArgs prog e cb as off ∧ as[i]? = some (.ref p) ∧
        cb.params[i + off]? = some (x, t, .ref)) ∧
      ∃ ts, h.targets = some ts ∧
        ∃ l ∈ resolve (stateBeforeLast c st0 evs) p, argLocHolds c.tc val store act l ts h.base = true := by
  have hnames' := hnames
  unfold Body.boundNames at hnames'
  have hE := drop_names _ _ hnames'
  rw [List.length_map] at hE
  have hlen : cb.params.length ≤ args.length := by
    have := congrArg List.length hnames'
    simp only [List.length_map, List.length_append] at this
    omega
  have hA : (args.take cb.params.length).length = cb.params.length := by
    rw [List.length_take, Nat.min_eq_left hlen]
  rcases Ev.callee_some he with ⟨eargs, d, rfl⟩ | ⟨tgt, eargs, rfl⟩
  · simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
      Bool.and_eq_true] at hm
    obtain ⟨hargs, hent⟩ := hm
    obtain ⟨h, p, sel, hmem, hsel, hres, hea, loc⟩ :=
      passed_param hnames hargs (Bool.and_eq_true_iff.mp hent).2 hk
    refine ⟨h, p, sel, substRow cb eargs 0, hmem, hsel, hres,
      by simp [Ev.calledRow, hcb], ?_, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hea, rfl⟩,
      ⟨eargs, 0, k, .inl ⟨f, ws, d, false, rfl, rfl, hcb⟩, hea, by simpa using hk⟩, loc⟩
    intro r hr hx
    exact ⟨k, substRow_mem hea (by simpa using hk) hr hx⟩
  · simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
      Bool.and_eq_true] at hm
    obtain ⟨⟨hd, _⟩, hent⟩ := hm
    obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hent).2
    obtain ⟨y, hk', h, hAk, hmem, hsame⟩ := entry_sameRef cb.params (args.take cb.params.length)
      (args.drop cb.params.length) (by omega) hE hall (by intro p y h hp; simp [hp])
      (by intro p y h hp; simp [hp]) (by intro a b; rfl) k x t hk
    split at hd
    · rename_i ty tys name v rest _ eq
      have hargs := (Bool.and_eq_true_iff.mp hd).2
      rw [eq] at hAk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hAk
        have hown := Held.isSome_of_sameRef hsame
        rw [← hAk.2] at hown
        simp [Held.targets] at hown
      | succ k =>
        simp only [List.getElem?_cons_succ] at hAk
        obtain ⟨p, sel, hea, hres, hsel, ts, hts, loc⟩ := argsMatch_ref hargs (i := k) (by simp [hAk])
          (Held.isSome_of_sameRef hsame)
        refine ⟨h, p, sel, substRow cb eargs 1, List.mem_of_mem_drop hmem, ?_, hres,
          by simp [Ev.calledRow, hcb], ?_, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hea, rfl⟩,
          ⟨eargs, 1, k, .inr ⟨tgt, f, ws, rfl, rfl, hcb⟩, hea, hk⟩, ts,
          (Held.targets_of_sameRef hsame).trans hts, by rw [Held.base_of_sameRef hsame]; exact loc⟩
        · rw [Held.sel?_of_sameRef hsame]
          exact Held.sel?_of_selects hsel
        · intro r hr hx
          exact ⟨k, substRow_mem hea hk hr hx⟩
    · contradiction

/-- At a realized call or update, the parameter of each `writes` entry of the
callee takes at its entry binding a reference that one of the locations of its
argument's place holds, and the entry substituted with that place is in the
call's row [EFF-5]. -/
theorem call_writes {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {b' : Body Ty} {node' : Node Ty} {e : Ev Ty}
    {callee : Nat} {writes : List (RPlace Ty)}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀) (hnode : R.nodeOf g₀.point = some (fn', j'))
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (hb : R.prog[fn']? = some b') (hn : b'.nodes[j']? = some node') (hlast : node'.evs.getLast? = some e)
    (hcallee : e.callee = some (callee, writes))
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧ args.map Prod.fst = cb.boundNames ∧
      (args.map Prod.fst).Nodup ∧
      ∃ a, R.stateAt fn' j' = some a ∧
      ∀ r ∈ cb.row, r.cat = .writes → ∃ h p sel sub i, (entryName r.path.param, h) ∈ args ∧ h.sel? = some sel ∧
        resolveFormation (ctxAt R.tc (R.pr fn') b' j') (R.val m₀ g₀) store₀ g₀.act [] p = some sel ∧
        e.calledRow R.prog = some (sub, writes) ∧ (i, .writes, r.path.subst p) ∈ sub ∧ p ∈ e.refArgs ∧
        (∃ as off i t, PassesArgs R.prog e cb as off ∧ as[i]? = some (.ref p) ∧
          cb.params[i + off]? = some (r.path.param, t, .ref)) ∧
        ∃ ts, h.targets = some ts ∧
          ∃ l ∈ resolve (stateBeforeLast (ctxAt R.tc (R.pr fn') b' j') a node'.evs) p,
            argLocHolds R.tc (R.val m₀ g₀) store₀ g₀.act l ts h.base = true := by
  have hz := realizes_at_node hreal hrun hnode
  unfold Realized.result at hres
  rw [hres] at hz
  obtain ⟨c, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hz
  obtain ⟨b'', hb'', hi, hnd, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb''
  obtain rfl := Option.some.inj hb''
  rw [hn] at hnd
  obtain rfl := Option.some.inj hnd
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have hcam := (stepLeaves_parts hleaves).callArgsMatch
  obtain ⟨hentry, hnames⟩ := call_control hlast hcallee hacts.2
  obtain ⟨_, hform, _, _, _, _, hwrites, _, hnamesF, _⟩ := hreal
  cases hcb : R.prog[callee]? with
  | none =>
    exfalso
    rcases Ev.callee_some hcallee with ⟨eargs, d, rfl⟩ | ⟨tgt, eargs, rfl⟩ <;>
      simp [callArgsMatch, hlast, hcb] at hcam
  | some cb =>
    rw [hcb] at hnames
    simp only [Option.map_some, Option.getD_some] at hnames
    have hnd : (args.map Prod.fst).Nodup := by
      rw [hnames]
      have h := List.all_eq_true.mp hnamesF cb (List.mem_of_getElem? hcb)
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    refine ⟨cb, rfl, hentry, hnames, hnd, st0, Realized.stateAt_of hb hi, ?_⟩
    intro r hr hw
    have hon : rowsOnRefParams R.prog = true := by
      unfold programFormed at hform
      simp only [Bool.and_eq_true] at hform
      exact hform.2.1
    have hpar := List.all_eq_true.mp (List.all_eq_true.mp hon cb (List.mem_of_getElem? hcb)) r hr
    obtain ⟨⟨x, t, mode⟩, hmem, hx⟩ := List.any_eq_true.mp hpar
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨h, p, sel, sub, hm, hsel, hfo, hcr, hsub, harg, ⟨as, off, n, passed⟩, loc⟩ := ref_param_arg hlast hcallee hcb hnames hcam hk
    obtain ⟨i, hi⟩ := hsub r hr rfl
    rw [hw] at hi
    exact ⟨h, p, sel, sub, i, hm, hsel, hfo, hcr, hi, harg, ⟨as, off, n, t, passed⟩, loc⟩

/-- Each implementation write lies below the recorded path for the
same operand. The paths are equal at a direct call. -/
theorem call_selects {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {b' : Body Ty} {node' : Node Ty} {e : Ev Ty}
    {callee : Nat} {writes : List (RPlace Ty)}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀) (hnode : R.nodeOf g₀.point = some (fn', j'))
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (hb : R.prog[fn']? = some b') (hn : b'.nodes[j']? = some node') (hlast : node'.evs.getLast? = some e)
    (hcallee : e.callee = some (callee, writes))
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧ args.map Prod.fst = cb.boundNames ∧
      (args.map Prod.fst).Nodup ∧
      ∀ r ∈ cb.row, r.cat = .writes → ∃ h w, (entryName r.path.param, h) ∈ args ∧ w ∈ writes ∧
        ∃ steps, steps <+: r.path.steps ∧
          concretize R.tc (R.val m₀ g₀) store₀ g₀.act w = rowReach steps h.sel? ∧
          (node'.formalRow = none → steps = r.path.steps) := by
  obtain ⟨cb, hcb, hentry, hnames, hnd, _, _, all⟩ := call_writes hreal hrun hnode hres hb hn hlast hcallee
  obtain ⟨_, _, _, _, _, _, hwrites, _⟩ := hreal
  refine ⟨cb, hcb, hentry, hnames, hnd, fun r hr hw => ?_⟩
  obtain ⟨h, p, sel, _, _, hm, hsel, hfo, _, _, _, ⟨as, off, n, _, passed, arg, param⟩, _⟩ := all r hr hw
  have sub : e.calledRow R.prog = some (substRow cb as off, writes) := by
    rcases passed with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨q, f, ws, rfl, rfl, body⟩
    · cases tail <;> simp [Ev.callee] at hcallee
      simp [Ev.calledRow, body, hcallee.2]
    · simp [Ev.callee] at hcallee
      simp [Ev.calledRow, body, hcallee.2]
  have hi := substRow_mem arg param hr rfl
  rw [hw] at hi
  obtain ⟨row, q, found, mem, written, _, pre, same⟩ :=
    writes_of_rows hwrites (List.mem_of_getElem? hb) (List.mem_of_getElem? hn)
      (Ev.mem_of_getLast? hlast) sub hi
  have decl : ∃ d, substRow d as off = row := by
    rcases passed with ⟨f, ws, dest, tail, rfl, rfl, body⟩ | ⟨a, f, ws, rfl, rfl, body⟩ <;>
      obtain ⟨d, _, eq⟩ := Option.map_eq_some_iff.mp found <;> exact ⟨d, eq⟩
  obtain ⟨d, rfl⟩ := decl
  obtain ⟨t, rfl, below⟩ := shared_operand (r := r.path) arg mem pre
  refine ⟨h, t.subst p, hm, written, t.steps, below, ?_, fun direct => below.eq_of_length ?_⟩
  · rw [concretize_subst, hsel]
    exact congrArg (rowReach t.steps) (concretize_of_resolveFormation hfo)
  · have size := congrArg (fun x : RPlace Ty => x.steps.length) (same direct)
    simp only [RowPath.subst, RPlace.extend, List.length_append, List.length_map] at size
    omega

omit [DecidableEq Ty] in
/-- Where a call binds its callee's names and pairs its entry copies
(`entriesPaired`), the reference parameter at position `k` takes a value bound
under its own name, and its entry binding the same reference. -/
private theorem paired_names {args : List (String × Held)} {cb : Body Ty}
    (hnames : args.map Prod.fst = cb.boundNames) (hent : entriesPaired cb args = true)
    {k : Nat} {x : String} {t : Ty} (hk : cb.params[k]? = some (x, t, .ref)) :
    ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true := by
  have hnames' := hnames
  unfold Body.boundNames at hnames'
  have hE := drop_names _ _ hnames'
  rw [List.length_map] at hE
  have hlen : cb.params.length ≤ args.length := by
    have := congrArg List.length hnames'
    simp only [List.length_map, List.length_append] at this
    omega
  have hA : (args.take cb.params.length).length = cb.params.length := by
    rw [List.length_take, Nat.min_eq_left hlen]
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hent
  obtain ⟨y, hx, hy, hAk, hmem, hsame⟩ := entry_sameRef cb.params (args.take cb.params.length)
    (args.drop cb.params.length) (by omega) hE hall (by intro p y h hp; simp [hp])
    (by intro p y h hp; simp [hp]) (by intro a b; rfl) k x t hk
  have same : y = x := by
    have h1 : ((args.take cb.params.length).map Prod.fst)[k]? = some y := by
      simp only [List.getElem?_map, hAk, Option.map_some]
    rw [List.map_take, hnames, Body.boundNames,
      show cb.params.length = (cb.params.map (fun x => x.fst)).length by simp, List.take_left,
      List.getElem?_map, hk] at h1
    simpa using h1.symm
  subst same
  exact ⟨hx, hy, List.mem_of_mem_take (List.mem_of_getElem? hAk), List.mem_of_mem_drop hmem, hsame⟩

/-- At a realized call or update of callee `cb`, the reference parameter at
position `k` takes a value bound under its own name, and its entry binding
the same reference (`entryArgsMatch`). -/
private theorem entry_pairs {c : Ctx Ty} {prog : OwnProgram Ty} {val : Valuation} {store : Store}
    {act : ActId} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {e : Ev Ty} {f : Nat} {ws : List (RPlace Ty)}
    {cb : Body Ty} (hl : evs.getLast? = some e) (he : e.callee = some (f, ws)) (hcb : prog[f]? = some cb)
    (hnames : args.map Prod.fst = cb.boundNames)
    (hm : callArgsMatch c prog val store act st0 evs rows (.call entry args dests resume) = true)
    {k : Nat} {x : String} {t : Ty} (hk : cb.params[k]? = some (x, t, .ref)) :
    ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true := by
  have hent : entryArgsMatch cb args = true := by
    rcases Ev.callee_some he with ⟨eargs, d, rfl⟩ | ⟨tgt, eargs, rfl⟩
    · simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
        Bool.and_eq_true] at hm
      exact hm.2
    · simp only [callArgsMatch, hl, hcb, paramTys, Option.map_some, Option.getD_some, List.length_map,
        Bool.and_eq_true] at hm
      exact hm.2
  exact paired_names hnames (Bool.and_eq_true_iff.mp hent).2 hk

/-- A realized call enters its callee's entry node and binds its callee's
names, distinct, each reference parameter with a value whose entry copy is
the same reference. -/
theorem call_entries {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {store₀ : Store} {evs₀ : List RowEvent} {entry resume : P} {args : List (String × Held)}
    {dests : List Place}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀)
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧
      args.map Prod.fst = cb.boundNames ∧ (args.map Prod.fst).Nodup ∧
      ∀ (k : Nat) (x : String) (t : Ty), cb.params[k]? = some (x, t, BindMode.ref) →
        ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true := by
  obtain ⟨fn, j, _, hz⟩ := source_of_control hreal hrun hres rfl
  unfold Realized.result at hres
  rw [hres] at hz
  obtain ⟨c, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hz
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have hcam := (stepLeaves_parts hleaves).callArgsMatch
  cases hl : node.evs.getLast? with
  | none => simp [callArgsMatch, hl] at hcam
  | some e =>
    obtain ⟨callee, ws, hcallee⟩ : ∃ f ws, e.callee = some (f, ws) := by
      cases e
      case call g eargs ws d tail =>
        cases tail
        · exact ⟨g, ws, by simp [Ev.callee]⟩
        · simp [callArgsMatch, hl] at hcam
      case update p g eargs ws => exact ⟨g, ws, by simp [Ev.callee]⟩
      all_goals simp [callArgsMatch, hl] at hcam
    obtain ⟨hentry, hnames⟩ := call_control hl hcallee hacts.2
    obtain ⟨_, _, _, _, _, _, _, _, hnamesF, _⟩ := hreal
    cases hcb : R.prog[callee]? with
    | none =>
      exfalso
      rcases Ev.callee_some hcallee with ⟨eargs, d, rfl⟩ | ⟨tgt, eargs, rfl⟩ <;>
        simp [callArgsMatch, hl, hcb] at hcam
    | some cb =>
      rw [hcb] at hnames
      simp only [Option.map_some, Option.getD_some] at hnames
      have hnd : (args.map Prod.fst).Nodup := by
        rw [hnames]
        have h := List.all_eq_true.mp hnamesF cb (List.mem_of_getElem? hcb)
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      exact ⟨callee, cb, hcb, hentry, hnames, hnd,
        fun k x t hk => entry_pairs hl hcallee hcb hnames hcam hk⟩

/-- What a realized self-tail transfer binds: its own function's entry node and
names, distinct, with the arguments its call event passes, judged in the state
before that event, and each reference parameter's entry copy [FN-10]. -/
theorem tail_binds {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {store₀ : Store} {evs₀ : List RowEvent} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀) (hnode : R.nodeOf g₀.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.tail entry args rel))
    (here : R.At m₀ → on m₀ := by realized_here) :
    R.nodeOf entry = some (fn, 0) ∧ args.map Prod.fst = b.boundNames ∧ (args.map Prod.fst).Nodup ∧
      entriesPaired b args = true ∧ ∃ a st eargs, R.stateAt fn j = some a ∧
        tailCallArgs (ctxAt R.tc (R.pr fn) b j) a node.evs = some (st, eargs) ∧
        argsMatch (ctxAt R.tc (R.pr fn) b j) (R.val m₀ g₀) store₀ g₀.act st (b.params.map (·.2.1)) eargs
          ((args.take b.params.length).map (·.2)) = true := by
  have hz := realizes_at_node hreal hrun hnode
  unfold Realized.result at hres
  rw [hres] at hz
  obtain ⟨c, st0, node', hat, hacts, hleaves⟩ := stepRealizes_ok hz
  obtain ⟨b', hb', hi, hn', rfl⟩ := nodeAt?_some hat
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨_, hentry, hnames, _⟩ := controlMatches_tail hacts.2
  have hcam := (stepLeaves_parts hleaves).callArgsMatch
  simp only [callArgsMatch] at hcam
  obtain ⟨⟨st, eargs⟩, first, matched⟩ := (Option.any_eq_true _ _).mp hcam
  simp only [Bool.and_eq_true] at matched
  obtain ⟨_, _, _, _, _, _, _, _, hnamesF, _⟩ := hreal
  have hnd : (args.map Prod.fst).Nodup := by
    rw [show args.map Prod.fst = b.boundNames from hnames]
    have h := List.all_eq_true.mp hnamesF b (List.mem_of_getElem? hb)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact ⟨hentry, hnames, hnd, matched.2, st0, st, eargs, Realized.stateAt_of hb hi, first, matched.1⟩

/-- A realized self-tail transfer enters its own function's entry node and
binds its names as a call does (`call_entries`) [FN-10]. -/
theorem tail_entries {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {store₀ : Store} {evs₀ : List RowEvent} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀)
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.tail entry args rel))
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧
      args.map Prod.fst = cb.boundNames ∧ (args.map Prod.fst).Nodup ∧
      ∀ (k : Nat) (x : String) (t : Ty), cb.params[k]? = some (x, t, BindMode.ref) →
        ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true := by
  obtain ⟨fn, j, hnode, hz⟩ := source_of_control hreal hrun hres rfl
  have hres' := hres
  unfold Realized.result at hres'
  rw [hres'] at hz
  obtain ⟨c, st0, node, hat, _, _⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, _, hn, rfl⟩ := nodeAt?_some hat
  obtain ⟨hentry, hnames, hnd, paired, _⟩ := tail_binds hreal hrun hnode hb hn hres
  exact ⟨fn, b, hb, hentry, hnames, hnd, fun k x t hk => paired_names hnames paired hk⟩

/-- At a realized self-tail transfer, the parameter of each `writes` entry of
the function takes at its entry binding a reference that one of the locations of
its argument's place holds, and the entry substituted with that place is in the
tail call's row [EFF-5, FN-10]. -/
theorem tail_writes {R : SeqRun C P Ty} {m₀ : Machine P} {s : StrandId} {st₀ : Strand P} {g₀ : Frame P}
    {fn j : Nat} {store₀ : Store} {evs₀ : List RowEvent} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} {b : Body Ty} {node : Node Ty}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀) (hnode : R.nodeOf g₀.point = some (fn, j))
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.tail entry args rel))
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ a st eargs, R.stateAt fn j = some a ∧
      tailCallArgs (ctxAt R.tc (R.pr fn) b j) a node.evs = some (st, eargs) ∧
      ∀ r ∈ b.row, ∃ h p sel i t, (entryName r.path.param, h) ∈ args ∧ h.sel? = some sel ∧
        resolveFormation (ctxAt R.tc (R.pr fn) b j) (R.val m₀ g₀) store₀ g₀.act [] p = some sel ∧
        (i, r.cat, r.path.subst p) ∈ substRow b eargs 0 ∧ eargs[i]? = some (.ref p) ∧
        b.params[i]? = some (r.path.param, t, .ref) ∧
        ∃ ts, h.targets = some ts ∧
          ∃ l ∈ resolve st p, argLocHolds R.tc (R.val m₀ g₀) store₀ g₀.act l ts h.base = true := by
  obtain ⟨_, hnames, _, paired, a, st, eargs, state, first, matched⟩ := tail_binds hreal hrun hnode hb hn hres
  refine ⟨a, st, eargs, state, first, ?_⟩
  obtain ⟨_, hform, _⟩ := hreal
  intro r hr
  have hon : rowsOnRefParams R.prog = true := by
    unfold programFormed at hform
    simp only [Bool.and_eq_true] at hform
    exact hform.2.1
  have hpar := List.all_eq_true.mp (List.all_eq_true.mp hon b (List.mem_of_getElem? hb)) r hr
  obtain ⟨⟨x, t, mode⟩, hmem, hx⟩ := List.any_eq_true.mp hpar
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨h, p, sel, mem, hsel, formed, passed, loc⟩ := passed_param hnames matched paired hk
  exact ⟨h, p, sel, k, t, mem, hsel, formed, substRow_mem passed (by simpa using hk) hr rfl, passed, hk, loc⟩

omit [DecidableEq Ty] in
/-- A step of a running frame that runs its row: the control it ends with,
applied to the machine just after its row, committed. -/
private theorem call_applied {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hrun : R.Running m s st f)
    (hres : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl)
    (hstep : stepBy R.code R.env m s = some m') :
    ∃ callers m'' e, st.frames = f :: callers ∧ m' = commit m'' e ∧
      applyControl R.env (m.afterStampedRow s store evs (rowStamp R.code m store st f callers ctl))
        (windowStrand { st with steps := st.steps + 1, frames := f :: callers } callers ctl
          (windowBoundary R.code m.store store st f callers ctl)) f callers ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next m'' e := by
  obtain ⟨_, hend, hs, hp, hm, callers, hfr⟩ := hrun
  have hid : st.id = s := by
    have h₁ : m.strands.find? (·.id == s) = some st := hs
    have h₂ := List.find?_some h₁
    simpa using h₂
  obtain ⟨m'', e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m'' e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  obtain ⟨hend', ⟨st₀, hs₀, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hst₀ : st₀ = st := Option.some.inj (hs₀.symm.trans hs)
  rw [hst₀] at hcomp
  rw [stepStrand_row hend hs hcomp hexh hp hm] at hss
  unfold rowStep at hss
  have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [hreach] at hss
  simp only [hfr, hres] at hss
  refine ⟨callers, m'', e, hfr, hm', ?_⟩
  rw [← hid, Machine.afterStampedRow_eq]
  exact hss

/-- A call binds its arguments in the next activation of its frame's origin. -/
theorem call_store {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {entry resume : P} {args : List (String × Held)} {dests : List Place}
    {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.call entry args dests resume) accs eff = .next m₂ e) :
    m₂.store = bindArgs m1.store (f.origin, (m1.counts f.origin).acts) args := by
  simp only [applyControl] at h
  cases h
  simp only [Machine.setStrand, Machine.setCounts, Machine.emit_store]

/-- A start binds its arguments in the started strand's first activation. -/
theorem start_store {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e) :
    m₂.store = bindArgs m1.store (f.origin ++ [(m1.counts f.origin).started], 0) args := by
  simp only [applyControl] at h
  cases h
  simp only [Machine.setStrand, Machine.setCounts, Machine.emit_store]

omit [DecidableEq Ty] in
/-- The step of a running frame whose row ends in a call begins the callee's
activation one frame above the caller's, at its entry, in the store the row
leaves with the callee's names bound. -/
theorem call_machine {R : SeqRun C P Ty} {m₀ m₁ : Machine P} {s : StrandId} {st₀ : Strand P}
    {g₀ : Frame P} {store₀ : Store} {evs₀ : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} (hrun : R.Running m₀ s st₀ g₀)
    (hres : execRow st₀.reach (Code.rowAt R.code g₀.point g₀.act) m₀.store [] =
      .ok store₀ evs₀ (.call entry args dests resume))
    (hstep : stepBy R.code R.env m₀ s = some m₁) :
    ∃ st₁ f₁, m₁.strand? s = some st₁ ∧ st₁.frames.head? = some f₁ ∧
      st₁.frames.length = st₀.frames.length + 1 ∧ f₁.point = entry ∧
      m₁.store = bindArgs store₀ f₁.act args ∧
      f₁.act = (g₀.origin, (m₀.counts g₀.origin).acts) ∧ m₁.strands = Strands.setL m₀.strands st₁ := by
  obtain ⟨callers, m'', e, hfr, rfl, hac⟩ := call_applied hrun hres hstep
  have hs : m₀.strand? s = some st₀ := hrun.2.2.1
  have hstrands : (m₀.afterStampedRow s store₀ evs₀
      (rowStamp R.code m₀ store₀ st₀ g₀ callers (.call entry args dests resume))).strands = m₀.strands := by
    simp only [Machine.afterStampedRow_eq, Machine.noteClaims_strands, Machine.emit_strands]
  have hstore : (m₀.afterStampedRow s store₀ evs₀
      (rowStamp R.code m₀ store₀ st₀ g₀ callers (.call entry args dests resume))).store = store₀ := by
    simp only [Machine.afterStampedRow_eq, Machine.noteClaims_store, Machine.emit_store]
  have h₁ : (commit m'' e).strand? s = some { st₀ with steps := st₀.steps + 1, frames :=
      { point := entry, act := (g₀.origin, ((m₀.afterStampedRow s store₀ evs₀
      (rowStamp R.code m₀ store₀ st₀ g₀ callers (.call entry args dests resume))).counts g₀.origin).acts),
        dests := dests, origin := g₀.origin } :: { g₀ with point := resume } :: callers } := by
    show Strands.strandAt m''.strands s = _
    rw [Strands.call_strands hac, hstrands]
    exact Strands.strandAt_setL_self hs rfl
  refine ⟨_, _, h₁, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp [hfr]
  · show m''.store = _
    simp only [call_store hac, hstore]
  · simp only [Machine.afterStampedRow_eq, Strands.noteClaims_counts, StepWalk.counts_emit]
    rfl
  · show m''.strands = _
    exact (Strands.call_strands hac).trans (congrArg (fun x => Strands.setL x _) hstrands)

private theorem ovPlaces_map (s : Option Sel) : ovPlaces s = (s.map Sel.places).getD [] := by
  cases s <;> rfl

/-- A prefix of the written row path selects a cover of each stored place.
This uses the storage projection, which omits captured lengths. -/
theorem heldRowPlaces_prefix {a b : RowPath} {v : Option Held} {q : Place}
    (pre : a.steps <+: b.steps) (mem : q ∈ heldRowPlaces b v) :
    ∃ y ∈ heldRowPlaces a v, y.covers q = true := by
  obtain ⟨rest, eq⟩ := pre
  unfold heldRowPlaces at mem ⊢
  rw [← eq, rowSels, List.foldl_append] at mem
  have inside : q ∈ ovPlaces (rowSels rest (rowSels a.steps (v.bind Held.sel?))) := by
    rw [ovPlaces_map]
    exact mem
  obtain ⟨y, hy, covers⟩ := rowSels_below inside
  refine ⟨y, ?_, covers⟩
  rw [ovPlaces_map] at hy
  exact hy

/-- A recorded path selects a cover of each place the callee can write
at entry. A captured range length has no stored place. At a direct call the
two select the same places, whatever the callee's valuation. -/
theorem entry_places_selected {R : SeqRun C P Ty} {m₀ m₁ : Machine P} {s : StrandId} {st₀ : Strand P}
    {g₀ : Frame P} {fn' j' : Nat} {store₀ : Store} {evs₀ : List RowEvent} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {b' : Body Ty} {node' : Node Ty} {e : Ev Ty}
    {callee : Nat} {writes : List (RPlace Ty)}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : R.RealizesOn on over)
    (hrun : R.Running m₀ s st₀ g₀) (hnode : R.nodeOf g₀.point = some (fn', j'))
    (hres : R.result m₀ st₀ g₀ = .ok store₀ evs₀ (.call entry args dests resume))
    (hb : R.prog[fn']? = some b') (hn : b'.nodes[j']? = some node') (hlast : node'.evs.getLast? = some e)
    (hcallee : e.callee = some (callee, writes)) (hstep : stepBy R.code R.env m₀ s = some m₁)
    (here : R.At m₀ → on m₀ := by realized_here) :
    ∃ st₁ f₁ cb, m₁.strand? s = some st₁ ∧ st₁.frames.head? = some f₁ ∧
      st₁.frames.length = st₀.frames.length + 1 ∧ R.nodeOf f₁.point = some (callee, 0) ∧
      R.prog[callee]? = some cb ∧ args.map Prod.fst = cb.boundNames ∧
      m₁.store = bindArgs store₀ f₁.act args ∧
      f₁.act = (g₀.origin, (m₀.counts g₀.origin).acts) ∧ m₁.strands = Strands.setL m₀.strands st₁ ∧
      ∀ r ∈ cb.row, r.cat = .writes → ∃ w ∈ writes,
        (∀ q ∈ heldRowPlaces r.path (m₁.store.root? (.binding f₁.act (entryName r.path.param))),
          ∃ y ∈ selPlaces R.tc (R.val m₀ g₀) store₀ g₀.act w, y.covers q = true) ∧
        (node'.formalRow = none → ∀ val : Valuation,
          selPlaces R.tc val m₁.store f₁.act r.path.place = selPlaces R.tc (R.val m₀ g₀) store₀ g₀.act w) := by
  obtain ⟨cb, hcb, hentry, names, hnd, hsel⟩ := call_selects hreal hrun hnode hres hb hn hlast hcallee
  obtain ⟨st₁, f₁, hs₁, hf₁, hlen, hpt, hstore, fresh, stacks⟩ := call_machine hrun hres hstep
  refine ⟨st₁, f₁, cb, hs₁, hf₁, hlen, by rw [hpt]; exact hentry, hcb, names, hstore, fresh, stacks, ?_⟩
  intro r hr hw
  obtain ⟨h, w, hm, hw', steps, ⟨rest, eq⟩, hc, same⟩ := hsel r hr hw
  refine ⟨w, hw', fun q hq => ?_, fun direct val => ?_⟩
  rotate_left
  · have reached : concretize R.tc val m₁.store f₁.act r.path.place =
        concretize R.tc (R.val m₀ g₀) store₀ g₀.act w := by
      rw [concretize_entry, hstore, bindArgs_root hnd hm, hc, same direct, Option.bind_some]
    unfold selPlaces
    rw [reached]
  rw [hstore, bindArgs_root hnd hm] at hq
  obtain ⟨y, hy, covers⟩ := heldRowPlaces_prefix (a := ⟨r.path.param, steps⟩) ⟨rest, eq⟩ hq
  refine ⟨y, ?_, covers⟩
  unfold selPlaces
  rw [hc]
  have reach := rowReach_places hy
  change y ∈ ovPlaces (rowReach steps h.sel?) at reach
  rw [ovPlaces_map] at reach
  exact reach

/-- Where every place a `writes` entry of a running frame's row selects lies
under one of `writes`'s places in `store₀`, every write the frame's step
makes to a binding of another activation does (`WritesUnderRow`), though not a
write rooted at an object's state: what remains of
`CallAliasing` once the places the callee's entries select are known to
narrow from those `entry_places_selected` gives. -/
theorem writes_under_call {R : SeqRun C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} {b : Body Ty} {val₀ : Valuation} {store₀ : Store} {act₀ : ActId}
    {writes : List (RPlace Ty)} (hr : R.runs m st f fn j) (hb : R.prog[fn]? = some b)
    (hin : ∀ e ∈ b.row, e.cat = .writes →
      ∀ q ∈ heldRowPlaces e.path (m.store.root? (.binding f.act (entryName e.path.param))),
      ∃ w ∈ writes, ∃ p ∈ selPlaces R.tc val₀ store₀ act₀ w, p.covers q = true)
    {store : Store} {evs : List RowEvent} {ctl : Control P} (hres : R.result m st f = .ok store evs ctl)
    {a : Access} (ha : a ∈ RowEvent.accesses evs) (hw : a.writes = true)
    (ho : OutsideActivation f.act a.place) :
    ∃ w ∈ writes, ∃ p ∈ selPlaces R.tc val₀ store₀ act₀ w, p.covers a.place = true := by
  obtain ⟨hp, ⟨s, hrun⟩, hn⟩ := hr
  obtain ⟨e, he, hcat, q, hq, hqa⟩ := stepWriteCover hp.1 hrun hn hb hres ha hw ho
  obtain ⟨w, hw', p, hp, hpq⟩ := hin e he hcat q hq
  exact ⟨w, hw', p, hp, ov_covers_trans hpq hqa⟩

end

end Kernel
