module

public import Whitefoot.ViewsProof.Program

/-!
# What EFF-5 compared of a call

`firstOverlap` finds nothing exactly when each compared pair with a write is
disjoint, and `eff5Check` is that of a call's own pairs. `effects_apart` and `selector_apart` read that off for two effects
of different arguments and for a key set beside a write, in the order the
reader asks; the rest says which effects a call has.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T K : Type}

theorem own_pair {effects feet sets : List CallEffect} {i j : Nat} {a b : CallEffect} (hi : effects[i]? = some a)
    (hj : effects[j]? = some b) (lt : i < j) (ne : a.arg ≠ b.arg) : (a, b) ∈ comparedPairs effects feet sets := by
  unfold comparedPairs
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩
  refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1, ?_⟩
  have differ : (a.arg != b.arg) = true := by simpa using ne
  simp only [hi, hj, lt, differ, ↓reduceIte]

theorem set_pair {effects feet sets : List CallEffect} {f a : CallEffect} (hf : f ∈ sets) (ha : a ∈ effects) :
    (f, a) ∈ comparedPairs effects feet sets := by
  unfold comparedPairs
  dsimp only
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)

variable [DecidableEq T] [TypeSys T] [ContractReads K]

omit [TypeSys T] [ContractReads K] in
theorem compared_apart {o : OverlapAt T} {pairs : List (CallEffect × CallEffect)}
    (h : (firstOverlap o pairs).isNone = true) {a b : CallEffect} (mem : (a, b) ∈ pairs)
    (writes : (a.access.write || b.access.write) = true) : o.disjoint a.access.path b.access.path = true := by
  unfold firstOverlap at h
  split at h
  · cases h
  · rename_i none
    have no := List.find?_eq_none.mp none (a, b) mem
    dsimp only at no
    rw [writes, Bool.true_and] at no
    cases d : o.disjoint a.access.path b.access.path with
    | true => rfl
    | false => rw [d] at no; exact absurd rfl no

/-- Acceptance separates every attributed offset read from every
write of a different argument, including a by-value move. -/
theorem borrow_offset_apart {callee : Boundary T K} {o : OverlapAt T} {site : CallSite}
    {i : Nat} {p : CodePath} {e : CallEffect} (ok : (callOperandCheck o callee site).isNone = true)
    (read : (i, p) ∈ site.borrowOffsets) (effect : e ∈ callAccesses callee site.args)
    (other : e.arg ≠ i) (write : e.access.write = true) :
    o.disjoint p e.access.path = true := by
  unfold callOperandCheck at ok
  let a : CallEffect := { arg := i, declared := none, access := { write := false, path := p } }
  have listed : a ∈ borrowOffsetEffects site.borrowOffsets :=
    List.mem_map.mpr ⟨(i, p), read, rfl⟩
  refine compared_apart (a := a) (b := e) ok (List.mem_append_left _ ?_) write
  exact List.mem_flatMap.mpr ⟨a, listed, List.mem_map.mpr ⟨e,
    List.mem_filter.mpr ⟨effect, by simp [a, other, write]⟩, rfl⟩⟩

/-- The owner write is compared in the opposite order. Argument zero of
an update keeps its owner and therefore supplies no such pair. -/
theorem borrow_owner_apart {callee : Boundary T K} {o : OverlapAt T} {site : CallSite}
    {i : Nat} {p : CodePath} {e : CallEffect} (ok : (callOperandCheck o callee site).isNone = true)
    (read : (i, p) ∈ site.borrowOffsets) (effect : e ∈ byValueEffects site.args)
    (other : e.arg ≠ i) (write : e.access.write = true) (field : e.access.path.steps.isEmpty = false)
    (move : (site.updates && e.arg == 0) = false) :
    o.disjoint { e.access.path with steps := [] } p = true := by
  let owner := { e with access := { e.access with path := { e.access.path with steps := [] } } }
  let a : CallEffect := { arg := i, declared := none, access := { write := false, path := p } }
  have listed : a ∈ borrowOffsetEffects site.borrowOffsets :=
    List.mem_map.mpr ⟨(i, p), read, rfl⟩
  unfold callOperandCheck at ok
  refine compared_apart (a := owner) (b := a) ok (List.mem_append_right _ ?_) (by simp [owner, write])
  refine List.mem_flatMap.mpr ⟨owner, List.mem_filterMap.mpr ⟨e, effect, ?_⟩,
    List.mem_map.mpr ⟨a, List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩), rfl⟩⟩
  · simp [write, field, move, owner]
  · exact List.mem_append_left _ (List.mem_append_right _ listed)
  · simpa [owner, a] using Ne.symm other

/-- Two effects of different arguments, one a write, are disjoint in the
order asked. -/
theorem effects_apart {self callee : Boundary T K} {o : OverlapAt T} {args : List CallArg} {feet sets : List CallEffect}
    (h : (firstOverlap (o.withRow self) (comparedPairs (callAccesses callee args) feet sets)).isNone = true)
    {a b : CallEffect}
    (ha : a ∈ callAccesses callee args) (hb : b ∈ callAccesses callee args) (ne : a.arg ≠ b.arg)
    (writes : (a.access.write || b.access.write) = true)
    (pa : (o.resolve a.access.path).any (Loc.plain o.tc) = true)
    (pb : (o.resolve b.access.path).any (Loc.plain o.tc) = true) :
    (o.withRow self).disjoint a.access.path b.access.path = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact compared_apart h (own_pair hi hj lt ne) writes
  · subst eq
    rw [hi] at hj
    cases hj
    exact absurd rfl ne
  · rw [disjoint_comm self o pa pb]
    exact compared_apart h (own_pair hj hi gt (Ne.symm ne)) (by rw [Bool.or_comm]; exact writes)

/-- A written effect is disjoint from each key set an argument depends on. -/
theorem selector_apart {self callee : Boundary T K} {o : OverlapAt T} {args : List CallArg}
    {site : CallSite} {feet : List CallEffect}
    (h : (firstOverlap (o.withRow self)
      (comparedPairs (callAccesses callee args) feet (keySetReads site))).isNone = true)
    {a : CallEffect} {s : Nat × CodePath}
    (ha : a ∈ callAccesses callee args) (hs : s ∈ site.selectors) (writes : a.access.write = true)
    (pa : (o.resolve a.access.path).any (Loc.plain o.tc) = true)
    (ps : (o.resolve s.2).any (Loc.plain o.tc) = true) :
    (o.withRow self).disjoint a.access.path s.2 = true := by
  rw [disjoint_comm self o pa ps]
  refine compared_apart (a := { arg := s.1, declared := none, access := { write := false, path := s.2 } }) h
    (set_pair (List.mem_map.mpr ⟨s, hs, rfl⟩) ha) ?_
  rw [writes, Bool.or_true]

omit [TypeSys T] [ContractReads K] in
/-- Disjoint paths of a node resolve to locations OWN-7 separates. -/
theorem locations_apart {o : OverlapAt T} {a b : CodePath} {l m : Loc T} (h : o.disjoint a b = true)
    (hl : o.resolve a = some l) (hm : o.resolve b = some m) : overlapsLoc o.tc o.pr l m = false := by
  unfold OverlapAt.disjoint at h
  rw [hl, hm] at h
  have e : judgeLoc o.tc o.pr l m = .disjoint := beq_iff_eq.mp h
  unfold overlapsLoc
  rw [e]
  rfl

/-! ## The effects of a call -/

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem mem_substRow {callee : Boundary T K} {args : List CallArg} {x : CallEffect} :
    x ∈ callee.substRow args ↔ ∃ e ∈ callee.row, ∃ i, callee.params.findIdx? (·.name == e.root) = some i ∧
      ∃ paths, args[i]? = some (.ref paths) ∧ ∃ p ∈ paths,
        x = { arg := i, declared := some e.steps,
              access := { write := e.cat == .writes,
                          path := { p with steps := p.steps ++ e.steps.map (substStep callee args) } } } := by
  unfold Boundary.substRow
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨e, he, ?_⟩
    split at hx
    · cases hx
    · rename_i i hi
      split at hx
      · rename_i paths hp
        obtain ⟨p, mem, eq⟩ := List.mem_map.mp hx
        exact ⟨i, hi, paths, hp, p, mem, eq.symm⟩
      · cases hx
  · rintro ⟨e, he, i, hi, paths, hp, p, mem, eq⟩
    refine ⟨e, he, ?_⟩
    simp only [hi, hp]
    exact List.mem_map.mpr ⟨p, mem, eq.symm⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The steps a cut row keeps hold no position to substitute. -/
theorem substStep_static (callee : Boundary T K) (args : List CallArg) (steps : List RStep) :
    (staticSteps steps).map (substStep callee args) = staticSteps steps := by
  unfold staticSteps
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i static
      rw [List.map_cons, ih]
      cases s <;> first | rfl | cases static
    · rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An effect of the cut row is one of the call that spares copied
arguments. -/
theorem substRow_sparing {callee : Boundary T K} {args : List CallArg} (kept : List CodePath) {x : CallEffect}
    (h : x ∈ callee.cut.substRow args) : x ∈ callee.cut.substRow (args.map (CallArg.sparing kept)) := by
  obtain ⟨e, he, i, hi, paths, hp, p, mem, eq⟩ := mem_substRow.mp h
  refine mem_substRow.mpr ⟨e, he, i, hi, paths, ?_, p, mem, ?_⟩
  · rw [List.getElem?_map, hp]
    rfl
  · obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    rw [eq]
    dsimp only
    rw [substStep_static, substStep_static]

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem row_accesses {callee : Boundary T K} {args : List CallArg} {x : CallEffect} (h : x ∈ callee.substRow args) :
    x ∈ callAccesses callee args := List.mem_append_left _ h

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem place_accesses {callee : Boundary T K} {args : List CallArg} {i : Nat} {move : Bool} {place : Option CodePath}
    {offsets : List CodePath} {v : String} {a : CodePath} (h : args[i]? = some (.byValue move place offsets v))
    (ha : a ∈ place.toList) :
    ({ arg := i, declared := none, access := { write := move, path := a } } : CallEffect) ∈
      callAccesses callee args := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩)
  simp only [h]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem offset_accesses {callee : Boundary T K} {args : List CallArg} {i : Nat} {move : Bool} {place : Option CodePath}
    {offsets : List CodePath} {v : String} {a : CodePath} (h : args[i]? = some (.byValue move place offsets v))
    (ha : a ∈ offsets) :
    ({ arg := i, declared := none, access := { write := false, path := a } } : CallEffect) ∈
      callAccesses callee args := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩)
  simp only [h]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A reference argument at a reference parameter is read whole by
`Boundary.wholeRefs`. -/
theorem whole_accesses {callee : Boundary T K} {args : List CallArg} {i : Nat} {paths : List CodePath} {a : CodePath}
    {p : BoundaryParam T} (names : (callee.params.map (·.name)).Nodup) (hp : callee.params[i]? = some p)
    (mode : p.mode ≠ .owned) (h : args[i]? = some (.ref paths)) (ha : a ∈ paths) :
    ∃ x ∈ callAccesses callee.wholeRefs args, x.arg = i ∧ x.access.path = a := by
  obtain ⟨hi, hpi⟩ := List.getElem?_eq_some_iff.mp hp
  have index : callee.params.findIdx? (·.name == p.name) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by rw [hpi]; exact beq_self_eq_true _, ?_⟩
    intro k hk same
    have eq : callee.params[k].name = p.name := beq_iff_eq.mp same
    have len : k < (callee.params.map (·.name)).length := by
      rw [List.length_map]; exact Nat.lt_trans hk hi
    have both : (callee.params.map (·.name))[k]? = (callee.params.map (·.name))[i]? := by
      rw [List.getElem?_map, List.getElem?_map, hp, List.getElem?_eq_getElem (Nat.lt_trans hk hi)]
      exact congrArg some eq
    have := (List.Nodup.getElem?_inj len names).mp both
    omega
  refine ⟨_, List.mem_append_left _ (mem_substRow.mpr
    ⟨{ cat := .reads, root := p.name, steps := [] }, ?_, i, index, paths, h, a, ha, rfl⟩), rfl, ?_⟩
  · refine List.mem_map.mpr ⟨p.name, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · rw [← hpi]; exact List.getElem_mem hi
    · simpa using mode
  · change ({ a with steps := a.steps ++ [] } : CodePath) = a
    rw [List.append_nil]

end ViewsProof
end Kernel
