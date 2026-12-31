module

public import Whitefoot.CallProof.HandBackNone
public import Whitefoot.SourceSitesFormed
public import Whitefoot.DescribeProof.JoinEdges
public import Whitefoot.DescribeProof.KnownReferents.Source

/-! # A permitted site gives its members no name to hand back

The judgment of a site refuses a member that binds a reference variable
outliving it (`MemberCtx.bindsReference`). What remains is a variable the
member declares inside itself. Its name has a position below the member's
region (`inner_deep`), and no name in scope where the member is launched has
one (`scope_shallow`). So the names a launch gives a permitted member to hand
back are none (`handsNothing`).

Nothing here formalizes a sentence of the specification: it is proof machinery
for the members of permitted sites.
-/

@[expose] public section


namespace Kernel.CallProof.PermittedHandBack

open DescribeProof DescribeProof.Formed

/-! ## The names in scope at a position -/

/-- `r` names a binding of a statement or block whose position has at most `n`
numbers. -/
def Shallow (n : Nat) (r : String) : Prop := ∃ y c, c ≠ [] ∧ c.length ≤ n ∧ r = binderName y c

theorem Shallow.mono {n m : Nat} {r : String} (h : Shallow n r) (le : n ≤ m) : Shallow m r := by
  obtain ⟨y, c, nz, small, eq⟩ := h
  exact ⟨y, c, nz, Nat.le_trans small le, eq⟩

private theorem lets_shallow : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String))
    (e : String × String), e ∈ letsBefore ss b j i env → e ∈ env ∨ Shallow (b.length + 1) e.2
  | [], _, _, _, _, _, h => .inl (by simpa only [letsBefore] using h)
  | s :: rest, b, j, i, env, e, h => by
    simp only [letsBefore] at h
    split at h
    · rcases lets_shallow rest b (j + 1) i _ e h with new | deep
      · rcases List.mem_append.mp new with own | old
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp own
          exact .inr ⟨x, b ++ [j], by simp, by simp, rfl⟩
        · exact .inl old
      · exact .inr deep
    · exact .inl h

private theorem in_shallow (keeps : Tree → SPos → List (String × String))
    (kept : ∀ s q, ∀ e ∈ keeps s q, ∃ y, e.2 = binderName y q) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)) (e : String × String),
      e ∈ scopeIn keeps ss b pos env → e ∈ env ∨ Shallow (b.length + pos.length) e.2
  | [], _, _, _, _, h => .inl (by simpa only [scopeIn] using h)
  | [i], ss, b, env, e, h => by
    simp only [scopeIn] at h
    exact lets_shallow ss b 0 i env e h
  | i :: k :: rest, ss, b, env, e, h => by
    have old : e ∈ letsBefore ss b 0 i env → e ∈ env ∨ Shallow (b.length + (i :: k :: rest).length) e.2 := by
      intro mem
      refine (lets_shallow ss b 0 i env e mem).imp id fun s => s.mono ?_
      simp only [List.length_cons]
      omega
    have here : ∀ s, e ∈ boundIn s k (b ++ [i, k]) ++ (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env) →
        e ∈ env ∨ Shallow (b.length + (i :: k :: rest).length) e.2 := by
      intro s mem
      rcases List.mem_append.mp mem with own | mem
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp own
        refine .inr ⟨x, b ++ [i, k], by simp, ?_, rfl⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · rcases List.mem_append.mp mem with own | mem
        · obtain ⟨y, eq⟩ := kept s _ e own
          refine .inr ⟨y, b ++ [i], by simp, ?_, eq⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        · exact old mem
    simp only [scopeIn] at h
    split at h
    · split at h
      · rcases in_shallow keeps kept rest _ _ _ e h with mem | deep
        · exact here _ mem
        · refine .inr (deep.mono ?_)
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · exact here _ h
    · exact old h

variable {f : SourceFn} {pos : SPos} {r : String}

private theorem before_shallow (mem : r ∈ rootsBefore f pos) : r ∈ f.params ∨ Shallow pos.length r := by
  unfold rootsBefore at mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  have deep := in_shallow (fun s q => if s.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else [])
    (by
      intro s q e mem
      dsimp only at mem
      split at mem
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨"#" ++ "upper", rfl⟩
        · obtain rfl := List.mem_singleton.mp hx
          exact ⟨"#" ++ "lower", rfl⟩
      · cases mem) pos f.body [] _ e he
  rcases deep with env | deep
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp env
    exact .inl (List.mem_reverse.mp hp)
  · exact .inr (deep.mono (by simp))

/-- A name in scope at a point is a parameter's or stands no deeper than the
point's statement, or than its first block from phase 2 on. -/
theorem scope_shallow (nz : pos ≠ []) {phase : Nat} (mem : r ∈ scopeOfPoint f pos phase) :
    r ∈ f.params ∨ Shallow pos.length r ∨ 2 ≤ phase ∧ Shallow (pos.length + 1) r := by
  have block : ∀ t, r ∈ (boundIn t 0 (pos ++ [0])).map Prod.snd → Shallow (pos.length + 1) r := by
    intro t mem
    obtain ⟨_, m, rfl⟩ := List.mem_map.mp mem
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp m
    exact ⟨y, pos ++ [0], by simp, by simp, rfl⟩
  unfold scopeOfPoint at mem
  dsimp only at mem
  rcases List.mem_append.mp mem with own | old
  · split at own
    · split at own
      · rename_i late
        have late : 2 ≤ phase := of_decide_eq_true (Bool.and_eq_true_iff.mp late).2
        rcases List.mem_append.mp own with h | h
        · exact .inr (.inr ⟨late, block _ h⟩)
        · refine .inr (.inl ?_)
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨"#" ++ "upper", pos, nz, Nat.le_refl _, rfl⟩
          · obtain rfl := List.mem_singleton.mp h
            exact ⟨"#" ++ "lower", pos, nz, Nat.le_refl _, rfl⟩
      · split at own
        · rename_i late
          exact .inr (.inr ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp late).2, block _ own⟩)
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp own
          exact .inr (.inl ⟨y, pos, nz, Nat.le_refl _, rfl⟩)
    · cases own
  · exact (before_shallow old).imp id Or.inl

private theorem info_some {q : SPos} {pi : PosInfo} (info : posInfo f q = some pi) :
    q ≠ [] ∧ pi.here = scopeOfPoint f q 0 ∧ pi.header = scopeOfPoint f q 2 := by
  unfold posInfo at info
  obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp info
  refine ⟨fun eq => ?_, rfl, rfl⟩
  rw [eq] at found
  cases found

/-- So a name in scope where a member is launched stands no deeper than the
member's region. -/
theorem launch_shallow {region : SPos} {outside : List String}
    (scope : HandBackHomes.LaunchScope f region outside) (mem : r ∈ outside) :
    r ∈ f.params ∨ Shallow region.length r := by
  rcases scope with ⟨pi, info, rfl⟩ | ⟨q, pi, rfl, info, rfl⟩
  · obtain ⟨nz, here, _⟩ := info_some info
    rw [here] at mem
    rcases scope_shallow nz mem with param | near | ⟨late, _⟩
    · exact .inl param
    · exact .inr near
    · exact absurd late (by decide)
  · obtain ⟨nz, _, header⟩ := info_some info
    rw [header] at mem
    rw [List.length_append, List.length_singleton]
    rcases scope_shallow nz mem with param | near | ⟨_, near⟩
    · exact .inl param
    · exact .inr (near.mono (Nat.le_succ _))
    · exact .inr near

/-! ## The names a member declares inside itself -/

private theorem loop_refs : ∀ p ∈ grammar, p.name = "for_stmt" → "expr" ∉ DeliveryProof.refsE p.rhs := by
  decide +kernel

private theorem loop_no_expr {t : Tree} (derived : RootTypes.Each RootTypes.Derived t) (kind : t.prod = "for_stmt") :
    t.kids.find? (·.prod == "expr") = none := by
  cases t with
  | leaf => simp [Tree.prod] at kind
  | node p ks =>
    obtain rfl : p = "for_stmt" := kind
    obtain ⟨pr, hp, shape⟩ := derived.self
    obtain ⟨inside, named⟩ := DeliveryProof.production_mem hp
    refine List.find?_eq_none.mpr fun k mem hit => ?_
    cases k with
    | leaf => simp [Tree.prod] at hit
    | node p js =>
      obtain rfl : p = "expr" := eq_of_beq hit
      exact loop_refs _ inside named (DeliveryProof.kid_ref shape mem)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)}

/-- The binder of a counted loop is no reference variable. -/
theorem counter_owned (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) {q : SPos} {s : Tree}
    (at_ : stmtAt f.body q = some s) (kind : s.stmt.prod = "for_stmt") (x : String) (n : Nat) :
    isReference f n (binderName x (q ++ [0])) = false := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [isReference]
    refine Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr fun yes => ?_, ?_⟩
    · exact RootTypes.param_binder reads hf
        (KnownReferents.ref_param reads hf (List.contains_iff_mem.mp yes)) x _ rfl
    · refine List.any_eq_false.mpr fun p _ yes => ?_
      split at yes
      · cases yes
      · rename_i u found
        have odd := stmtAt_length _ _ _ found
        have odd' := stmtAt_length _ _ _ at_
        rcases Bool.or_eq_true_iff.mp yes with declared | inside
        · obtain ⟨y, _, same⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp declared).1
          have pos := JoinEdges.binder_position (fun eq => by rw [eq] at odd; cases odd) (by simp) (eq_of_beq same)
          rw [pos, List.length_append, List.length_singleton] at odd
          omega
        · obtain ⟨form, inside⟩ := Bool.and_eq_true_iff.mp inside
          obtain ⟨k, _, inside⟩ := List.any_eq_true.mp inside
          obtain ⟨y, _, same⟩ := List.any_eq_true.mp inside
          have pos := JoinEdges.binder_position (by simp) (by simp) (eq_of_beq same)
          obtain rfl : p = q := (List.append_inj' pos rfl).1
          obtain rfl : u = s := Option.some.inj (found.symm.trans at_)
          have none_ := loop_no_expr (RootTypes.stmt_derived reads hf at_) kind
          have plain : valueForm? u.stmt = none := by simp [valueForm?, kind]
          rw [plain, Option.getD_none, none_, kind] at form
          exact absurd form (by decide)

private theorem inner_deep {m : SoloMember}
    (loop : ∀ q, m = .iteration q → ∀ x, isReference f ((fnPositions f).length + 1) (binderName x (q ++ [0])) = false)
    (loops : ∀ q, m = .iteration q → ∃ t, stmtAt f.body q = some t)
    (mem : r ∈ declaredInside m f) (refers : isReference f ((fnPositions f).length + 1) r = true) :
    ∃ x c, r = binderName x c ∧ m.region.length < c.length := by
  unfold declaredInside at mem
  rcases List.mem_append.mp mem with binder | below
  · cases m with
    | statement => exact absurd binder List.not_mem_nil
    | iteration q =>
      obtain ⟨t, at_⟩ := loops q rfl
      have binder : r ∈ ((stmtAt f.body q).map fun s => (bindsIn s.stmt 0).map (binderName · (q ++ [0]))).getD [] :=
        binder
      rw [at_, Option.map_some, Option.getD_some] at binder
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp binder
      rw [loop q rfl x] at refers
      cases refers
  · obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp below
    have pre : m.region <+: p := List.isPrefixOf_iff_prefix.mp (List.mem_filter.mp hp).2
    have le := pre.length_le
    rcases List.mem_append.mp mem with own | block
    · by_cases here : (p == m.region) = true
      · rw [if_pos here] at own
        cases own
      · rw [if_neg here] at own
        unfold declaredBy at own
        split at own
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp own
          exact ⟨x, p, rfl, Nat.lt_of_le_of_ne le fun eq => here (beq_iff_eq.mpr (pre.eq_of_length eq).symm)⟩
        · cases own
    · split at block
      · obtain ⟨k, _, mem⟩ := List.mem_flatMap.mp block
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
        refine ⟨x, p ++ [k], rfl, ?_⟩
        rw [List.length_append, List.length_singleton]
        omega
      · cases block

/-! ## What the judgment refuses -/

private theorem memberOf_binds {outer : List SoloMember} {m : SoloMember} {cells : List String}
    {within : List (List SoloMember)} {v : Member SitePlace × Bool}
    (h : memberOf prm src f outer m cells within = some v) :
    (MemberCtx.of prm src f outer m cells within).bindsReference = false := by
  cases m with
  | statement first p =>
    unfold memberOf at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i no
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at no
        exact no.2.1
  | iteration q =>
    unfold memberOf at h
    dsimp only at h
    split at h
    · cases h
    · rename_i no
      exact Bool.eq_false_iff.mpr no

private theorem permitted_binds {s : SourceSite} (ok : sitePermitted prm src s = true)
    (fn : src.fn? s.fn = some f) {m : SoloMember} (hm : m ∈ s.solo) :
    ∃ cells, (MemberCtx.of prm src f s.outer m cells s.inner).bindsReference = false := by
  unfold sitePermitted SourceSite.members membersOf at ok
  rw [fn] at ok
  dsimp only at ok
  cases views : s.solo.mapM (fun m => memberOf prm src f s.outer m
      ((cellsOf prm src f s.outer s.serves s.solo).map (·.root)) s.inner) with
  | none =>
    rw [views] at ok
    cases ok
  | some ms =>
    obtain ⟨_, _, view⟩ := (mapM_some_each views).2 m hm
    exact ⟨_, memberOf_binds view⟩

/-- What the type table says of the reference variables of a source: it gives
none of them the type of an owned value. A variable it has no type for counts
as a reference in the judgment of a site. -/
def ReferenceTypes (prm : RowParams) (src : Source) : Prop :=
  ∀ f ∈ src.fns, ∀ n, isReference f ((fnPositions f).length + 1) n = true →
    ∀ u, (siteBindings src f prm).lookup n ≠ some (.owned u)

private theorem bound_binding {region : SPos} {outside : List String} (mem : r ∈ boundRefs f region outside) :
    r ∈ outside ∧ isReference f ((fnPositions f).length + 1) r = true ∧
      ∃ q ∈ fnPositions f, region.isPrefixOf q = true ∧ ∃ b, sourceBindingAt f q = some b ∧ b.name = r := by
  unfold boundRefs at mem
  obtain ⟨listed, sees⟩ := List.mem_filter.mp mem
  obtain ⟨here, refers⟩ := Bool.and_eq_true_iff.mp sees
  obtain ⟨q, hq, bound⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp listed)
  refine ⟨List.contains_iff_mem.mp here, refers, q, hq, ?_⟩
  have bound : Option.bind (guard (region.isPrefixOf q = true) : Option Unit) (fun _ =>
      Option.bind (sourceBindingAt f q) fun b =>
        Option.bind (guard (b.declaration.all (· == region) = true) : Option Unit) fun _ => some b.name) = some r :=
    bound
  obtain ⟨_, pass, bound⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨b, at_, rest⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨_, _, name⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨?_, b, at_, Option.some.inj name⟩
  by_cases under : region.isPrefixOf q = true
  · exact under
  · rw [guard, if_neg under] at pass
    cases pass

/-- **A permitted site hands nothing back.** -/
theorem handsNothing {c : SiteCode} (reads : StateReading c.base.source prm sp consts)
    (types : ReferenceTypes c.base.params c.base.source)
    (formed : SitesFormed c) (permitted : SitesPermitted c) : c.handsNothing = true := by
  refine List.all_eq_true.mpr fun s hs => ?_
  cases fn : c.base.source.fn? s.fn with
  | none => rfl
  | some f =>
    have hf : f ∈ c.base.source.fns := List.mem_of_find?_eq_some fn
    show (s.solo.all fun m => f.handsNothing m.region) = true
    refine List.all_eq_true.mpr fun m hm => ?_
    have loops : ∀ q, m = .iteration q → ∃ t, stmtAt f.body q = some t ∧ t.stmt.prod = "for_stmt" := by
      rintro q rfl
      obtain ⟨f', fn', _, shape⟩ := formed s hs
      obtain rfl : f' = f := Option.some.inj (fn'.symm.trans fn)
      unfold SourceSite.solo at hm
      cases form : s.form with
      | run =>
        rw [form] at hm
        obtain ⟨_, _, no⟩ := List.mem_map.mp hm
        cases no
      | loop | certified =>
        rw [form] at hm shape
        obtain rfl : q = s.first := SoloMember.iteration.inj (List.mem_singleton.mp hm)
        obtain ⟨pi, info, kind, _⟩ := shape
        unfold posInfo at info
        obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp info
        exact ⟨t, at_, kind⟩
    have none_ : ∀ outside, HandBackHomes.LaunchScope f m.region outside → boundRefs f m.region outside = [] := by
      intro outside scope
      refine List.eq_nil_iff_forall_not_mem.mpr fun n mem => ?_
      obtain ⟨here, refers, q, hq, under, b, at_, rfl⟩ := bound_binding mem
      obtain ⟨cells, binds⟩ := permitted_binds (permitted s hs) fn hm
      unfold MemberCtx.bindsReference at binds
      have one := List.any_eq_false.mp (Bool.or_eq_false_iff.mp binds).2 q (List.mem_filter.mpr ⟨hq, under⟩)
      have forms : (FnReads.of c.base.params c.base.source f).formsAt q = some (b.name, b.value.bind borrowedBy) := by
        unfold FnReads.formsAt
        rw [show sourceBindingAt (FnReads.of c.base.params c.base.source f).f q = some b from at_, Option.bind_some]
        refine if_neg fun hit => ?_
        split at hit
        · rename_i u eq
          exact types f hf _ refers u eq
        · cases hit
      have forms : (MemberCtx.of c.base.params c.base.source f s.outer m cells s.inner).formsAt q =
          some (b.name, b.value.bind borrowedBy) := forms
      rw [forms] at one
      simp only [Option.any_some, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false'] at one
      have inner : b.name ∈ declaredInside m f := List.contains_iff_mem.mp one.2
      obtain ⟨x, k, name, deep⟩ := inner_deep
        (fun q eq x => by
          obtain ⟨t, at_, kind⟩ := loops q eq
          exact counter_owned reads hf at_ kind x _)
        (fun q eq => (loops q eq).imp fun _ h => h.1) inner refers
      rcases launch_shallow scope here with param | ⟨y, k', nz, near, name'⟩
      · exact RootTypes.param_binder reads hf param x k name
      · have same := JoinEdges.binder_position (fun eq => by rw [eq] at deep; exact Nat.not_lt_zero _ deep) nz
          (name.symm.trans name')
        rw [same] at deep
        omega
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · cases info : posInfo f m.region with
      | none => rfl
      | some pi => exact List.isEmpty_iff.mpr (none_ _ (.inl ⟨pi, info, rfl⟩))
    · by_cases last : m.region.getLast? = some 0
      · obtain ⟨q, eq⟩ := List.getLast?_eq_some_iff.mp last
        refine Bool.or_eq_true_iff.mpr (.inr ?_)
        cases info : posInfo f m.region.dropLast with
        | none => rfl
        | some pi =>
          have split : m.region = m.region.dropLast ++ [0] := by rw [eq, List.dropLast_concat]
          exact List.isEmpty_iff.mpr (none_ _ (.inr ⟨_, pi, split, info, rfl⟩))
      · exact Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr last))

#print axioms handsNothing

end Kernel.CallProof.PermittedHandBack
