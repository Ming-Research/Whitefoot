module

public import Whitefoot.StateSource

/-!
# What a call of a declared function is (part L8, #2023)

An expression that calls a declared function calls a function of the source, the
instance of a library or host function, or an operation the rows carry out where
the call stands (`declared_cases`); one that starts a call starts a function of
the source or an instance (`started_cases`).
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {prm : RowParams} {src : Source} {caller : String} {e : Tree}

theorem instance_shape {t : CallTarget} {ts : List Tree} (h : instanceOf? prm src caller none e = some (t, ts)) :
    ∃ ck n, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = false ∧
      resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t := by
  unfold instanceOf? at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      split at h
      · rename_i n callee
        obtain ⟨t', inst, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        refine ⟨ck, n, kids, ?_, callee, inst⟩
        cases m : hasLeaf ck "spawn" with
        | false => rfl
        | true => exact absurd (by simp [m]) marks
      · cases h
  · cases h

/-- A call of an instance that starts nothing is no self-tail transfer. -/
theorem instance_unmarked {t : CallTarget} {ts ck : List Tree} (h : instanceOf? prm src caller none e = some (t, ts))
    (kids : e.kids = [.node "call" ck]) : hasLeaf ck "musttail" = false := by
  cases mark : hasLeaf ck "musttail" with
  | false => rfl
  | true => simp [instanceOf?, kids, mark] at h

theorem startInstance_shape {t : CallTarget} {ts : List Tree}
    (h : instanceOf? prm src caller (some "spawn") e = some (t, ts)) :
    ∃ ck n, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = true ∧
      resolveCall prm src (.node "call" ck) = .external n ∧ instanceAt prm caller (.node "call" ck) = some t := by
  unfold instanceOf? at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      split at h
      · rename_i n callee
        obtain ⟨t', inst, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        refine ⟨ck, n, kids, ?_, callee, inst⟩
        cases m : hasLeaf ck "spawn" with
        | true => rfl
        | false => exact absurd (by simp [m]) marks
      · cases h
  · cases h

/-- A call of a function of the source is no call of an instance. -/
theorem callOf_instance {r : SourceFn × List (String × Tree)} (h : callOf prm src e = some r) :
    instanceOf? prm src caller none e = none := by
  cases inst : instanceOf? prm src caller none e with
  | none => rfl
  | some x =>
    obtain ⟨t, ts⟩ := x
    obtain ⟨ck, n, kids, _, callee, _⟩ := instance_shape inst
    unfold callOf at h
    rw [kids] at h
    simp [callee] at h

variable {σ : StateSetting} {sp : SourceStateParams σ}

/-- What an expression that calls a declared function calls. -/
theorem declared_cases {dc : DeclaredCall σ} (h : declaredCall? prm sp src caller e = some dc) :
    (∃ g as d, callOf prm src e = some (g, as) ∧ sp.declared g.name = some d ∧
      dc = { callee := g.name, decl := d, args := as, way := .body }) ∨
    (∃ t as d, callOf prm src e = none ∧ instanceOf? prm src caller none e = some (t, as) ∧
      sp.declared t.name = some d ∧
      dc = { callee := t.name, decl := d, args := (t.params.map (·.1)).zip as, way := .target t }) ∨
    ∃ ck row d args, callOf prm src e = none ∧ instanceOf? prm src caller none e = none ∧
      e.kids = [.node "call" ck] ∧ (hasLeaf ck "musttail" || hasLeaf ck "spawn") = false ∧
      resolveCall prm src (.node "call" ck) = .operation row ∧ sp.declared row = some d ∧
      dc = { callee := row, decl := d, args, way := .inPlace (rowKeyOf row (callTargs ck)) } := by
  unfold declaredCall? at h
  cases called : callOf prm src e with
  | some r =>
    obtain ⟨g, as⟩ := r
    simp only [called] at h
    obtain ⟨d, found, eq⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨g, as, d, rfl, found, eq.symm⟩
  | none =>
    refine .inr ?_
    cases inst : instanceOf? prm src caller none e with
    | some r =>
      obtain ⟨t, as⟩ := r
      simp only [called, inst] at h
      obtain ⟨d, found, eq⟩ := Option.map_eq_some_iff.1 h
      exact .inl ⟨t, as, d, rfl, rfl, found, eq.symm⟩
    | none =>
      refine .inr ?_
      simp only [called, inst] at h
      split at h
      · rename_i ck kids
        split at h
        · cases h
        · rename_i marks
          split at h
          · rename_i row callee
            obtain ⟨d, found, eq⟩ := Option.map_eq_some_iff.1 h
            exact ⟨ck, row, d, _, rfl, rfl, kids, Bool.eq_false_iff.2 marks, callee, found, eq.symm⟩
          · cases h
      · cases h

/-- The declaration follows the selected callee, including a linked instance. -/
theorem CallEdges.declared_of {dc : DeclaredCall σ} (h : declaredCall? prm sp src caller e = some dc) :
    sp.declared dc.callee = some dc.decl := by
  rcases declared_cases h with ⟨_, _, _, _, found, rfl⟩ | ⟨_, _, _, _, _, found, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, found, rfl⟩
  all_goals exact found

/-- The symbolic declaration passes exactly the operands of the
physical row. The name check also rules out truncation in either zip. -/
theorem CallEdges.declared_tail {fn : SourceFn} {dc : DeclaredCall σ}
    (resolved : declaredTail? prm sp src fn e = some dc) :
    sp.declared dc.callee = some dc.decl ∧ dc.callee = fn.name ∧
    dc.args.map (·.1) = fn.modes.map (·.1) ∧
    tailArgs prm src fn e = some (dc.args.map (·.2)) := by
  unfold declaredTail? at resolved
  obtain ⟨as, actual, rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨d, decl, made⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at made
  split at made
  · rename_i check
    obtain ⟨order, size⟩ := check
    obtain rfl := Option.some.inj made
    exact ⟨decl, rfl, (List.map_fst_zip (Nat.le_of_eq size)).trans order,
      actual.trans (congrArg some (List.map_snd_zip (Nat.le_of_eq size.symm)).symm)⟩
  · cases made

theorem CallEdges.declared_tail_ends {fn : SourceFn} {dc : DeclaredCall σ}
    (resolved : declaredTail? prm sp src fn e = some dc) : dc.endsRow = true := by
  unfold declaredTail? at resolved
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at made
  split at made <;> cases made
  rfl

/-- A self-tail transfer is no call that returns to the caller's row. -/
theorem tail_plain {fn : SourceFn} {as : List Tree} (self : tailArgs prm src fn e = some as) (name : String) :
    callOf prm src e = none ∧ declaredCall? prm sp src name e = none := by
  unfold tailArgs at self
  split at self
  · rename_i ck kids
    split at self
    · rename_i marked
      split at self
      · rename_i n resolved
        have uncalled : callOf prm src e = none := by simp [callOf, kids, marked]
        have unnamed : instanceOf? prm src name none e = none := by simp [instanceOf?, kids, resolved]
        exact ⟨uncalled, by simp [declaredCall?, uncalled, unnamed, kids, marked]⟩
      · cases self
    · cases self
  · cases self

/-- A call that returns to the caller's row is no self-tail transfer. -/
theorem no_transfer {fn : SourceFn} {name : String}
    (calls : ¬ (callOf prm src e = none ∧ declaredCall? prm sp src name e = none)) :
    declaredTail? prm sp src fn e = none := by
  cases self : tailArgs prm src fn e with
  | none => simp [declaredTail?, self]
  | some as => exact (calls (tail_plain self name)).elim

/-- A call an expression makes of a function of the source is of its body. -/
theorem declared_body {g : SourceFn} {as : List (String × Tree)} {dc : DeclaredCall σ}
    (called : callOf prm src e = some (g, as)) (h : declaredCall? prm sp src caller e = some dc) :
    dc.callee = g.name ∧ dc.way = .body ∧ dc.endsRow = true := by
  rcases declared_cases h with ⟨g', as', d, called', _, rfl⟩ | ⟨_, _, _, none_, _⟩ | ⟨_, _, _, _, none_, _⟩
  · rw [called] at called'
    cases called'
    exact ⟨rfl, rfl, rfl⟩
  · rw [called] at none_
    cases none_
  · rw [called] at none_
    cases none_

/-- One it makes of an instance is of that instance. -/
theorem declared_target {t : CallTarget} {as : List Tree} {dc : DeclaredCall σ}
    (inst : instanceOf? prm src caller none e = some (t, as)) (h : declaredCall? prm sp src caller e = some dc) :
    dc.callee = t.name ∧ dc.way = .target t ∧ dc.endsRow = true := by
  rcases declared_cases h with ⟨_, _, _, called, _⟩ | ⟨t', _, _, _, inst', _, rfl⟩ | ⟨_, _, _, _, _, none_, _⟩
  · rw [callOf_instance (caller := caller) called] at inst
    cases inst
  · rw [inst] at inst'
    cases inst'
    exact ⟨rfl, rfl, rfl⟩
  · rw [inst] at none_
    cases none_

/-- What an expression that starts a call starts. -/
theorem started_cases {callee : String} {args : List (String × Tree)}
    (h : startedCall? prm src caller e = some (callee, args)) :
    (∃ g, spawnOf prm src e = some (g, args) ∧ callee = g.name) ∨
      ∃ t as, spawnOf prm src e = none ∧ instanceOf? prm src caller (some "spawn") e = some (t, as) ∧
        callee = t.name ∧ args = (t.params.map (·.1)).zip as := by
  unfold startedCall? at h
  cases spawned : spawnOf prm src e with
  | some r =>
    obtain ⟨g, as⟩ := r
    simp only [spawned, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨g, rfl, rfl⟩
  | none =>
    simp only [spawned] at h
    obtain ⟨⟨t, as⟩, inst, eq⟩ := Option.map_eq_some_iff.1 h
    cases eq
    exact .inr ⟨t, as, rfl, inst, rfl, rfl⟩

end Kernel.DescribeProof
