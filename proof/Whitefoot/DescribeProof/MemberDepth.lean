module

public import Whitefoot.DescribeProof.LoopIdentity
public import Whitefoot.DescribeProof.MemberHomes

/-!
# Tracing a member backwards through a machine step

A tag above the old stack height must be fresh. At an old depth, the
continuation of a plain frame cannot acquire a member identity.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach FrameStep

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {src : StepSource}
  {x y : Strand SourcePt} {a : Loop.Tag} {tail : List Loop.Tag}

private theorem strip {d : ActId} {rest : List ActId} {N : List Key} {A : List ActId}
    (fresh : ∀ k ∈ N, ¬ Allocated m k.1) (old : Allocated m d)
    (sub : d :: rest <:+ N.map Prod.fst ++ A) : d :: rest <:+ A := by
  induction N with
  | nil => exact sub
  | cons k ks ih =>
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · exact absurd ((List.cons.inj eq).1 ▸ old : Allocated m k.1) (fresh k List.mem_cons_self)
    · exact ih (fun j hj => fresh j (List.mem_cons_of_mem _ hj)) sub

theorem tagActs (x : Strand SourcePt) :
    (Loop.view x.mode x.frames).map Prod.fst = (FrameReach.keys x).map Prod.fst := by
  cases x.mode <;> cases h : x.frames <;>
    simp [Loop.view, FrameReach.keys, h, List.map_map, Function.comp_def, Loop.tag, FrameReach.key]

private theorem depth {new gone B} (turn : Turn m x y new gone B)
    (old : Allocated m a.1) (sub : a :: tail <:+ Loop.view y.mode y.frames) :
    tail.length < (Loop.view x.mode x.frames).length := by
  have mapped := sub.map (fun t => t.1)
  rw [tagActs] at mapped
  suffices tail.length < (FrameReach.keys x).length by simpa [Loop.size, FrameReach.keys] using this
  have le := mapped.length_le
  simp only [List.length_map, List.length_cons] at le
  cases turn with
  | push _ _ hx hy _ _ fresh =>
    rw [hx]
    rw [hy, List.map_append, List.map_cons] at mapped
    have bound := (strip (fun k hk => (fresh k hk).1) old mapped).length_le
    simpa [Nat.lt_succ_iff] using bound
  | same eq | drop eq | joined _ eq => rw [eq] at le; exact le
  | pop _ _ hx hy | discard _ _ hx hy | link _ _ hx hy | tail _ _ hx hy =>
    rw [hx]
    rw [hy] at le
    simp only [List.length_cons] at * <;> omega

private theorem previous {P : Prop} {xs ys : List Loop.Tag} (ok : P) (move : Loop.Move P xs ys)
    (sub : a :: tail <:+ ys) (deep : tail.length < xs.length) {w : MemberAt}
    (member : a.2.2 = some w) : a ∈ xs := by
  cases move with
  | same => exact sub.subset List.mem_cons_self
  | pop => exact List.mem_cons_of_mem _ (sub.subset List.mem_cons_self)
  | push t z rest pre keep plain =>
    have below : a :: tail <:+ z :: rest :=
      List.suffix_of_suffix_length_le sub (List.suffix_append _ _) deep
    rcases List.suffix_cons_iff.mp below with eq | lower
    · have az := (List.cons.inj eq).1
      cases role : t.2.2 with
      | none =>
        rw [az, plain ok role] at member
        cases member
      | some w' => exact List.mem_cons.mpr (.inl (az.trans (keep w' role)))
    · exact List.mem_cons_of_mem _ (lower.subset List.mem_cons_self)

theorem priorTag (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (live : u.ended = none) (hy : y ∈ u.strands) (ha : a ∈ Loop.view y.mode y.frames)
    (old : Allocated m a.1) {w : MemberAt} (member : a.2.2 = some w) :
    ∃ x ∈ m.strands, a ∈ Loop.view x.mode x.frames := by
  have inv := struct_reaches reach
  rcases taken inv.inv inv.nd inv.org step with ⟨eq, _⟩ | ⟨x, X, new, gone, B, get, moved, _⟩
  · exact ⟨y, eq ▸ hy, ha⟩
  rcases moved.strands y hy with eq | ⟨mem, _⟩ | born
  · subst X
    have found := strand?_of_nodup (struct_reaches (reach.tail step)).nd hy
    rw [moved.id, Lineage.foundId get] at found
    obtain ⟨pre, rest, eq⟩ := List.append_of_mem ha
    have sub : a :: rest <:+ Loop.view y.mode y.frames := ⟨pre, eq.symm⟩
    exact ⟨x, List.mem_of_find?_eq_some get,
      previous ok (Loop.stepMove settle reach step live get found) sub (depth moved.turn old sub) member⟩
  · exact ⟨y, mem, ha⟩
  · have fresh := Struct.moved_born moved y born
    have mem : a.1 ∈ (Loop.view y.mode y.frames).map Prod.fst := List.mem_map_of_mem ha
    rw [tagActs, fresh.keys] at mem
    have eq : a.1 = (y.id, 0) := List.mem_singleton.mp mem
    rw [eq] at old
    exact absurd old.2 fresh.fresh

#print axioms priorTag

end Kernel.DescribeProof.MemberStacks
