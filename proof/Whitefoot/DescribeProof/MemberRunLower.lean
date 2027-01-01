module

public import Whitefoot.DescribeProof.MemberRunPhysical

/-!
# A lower frame cannot hold a reference into a frame above it

Read the order directly from the stack. A new upper activation cannot
occur in any value yet. While both frames remain, a write into the lower
one can name only its own roots or roots it already held.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach FrameStep

variable {c : Started SiteCode} {env : Env} {m u : Machine SourcePt} {src : StepSource}
  {x y : Strand SourcePt} {a d : ActId} {tail : List ActId}

def stackActs (x : Strand SourcePt) := (FrameReach.keys x).map Prod.fst

def LowerOnStack (m : Machine SourcePt) (a d : ActId) : Prop :=
  ∃ y ∈ m.strands, ∃ tail, d :: tail <:+ stackActs y ∧ a ∈ tail

private theorem stripFresh {N : List Key} {A : List ActId}
    (fresh : ∀ k ∈ N, ¬ Allocated m k.1) (old : Allocated m d)
    (sub : d :: tail <:+ N.map Prod.fst ++ A) : d :: tail <:+ A := by
  induction N with
  | nil => exact sub
  | cons k ks ih =>
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · exact absurd ((List.cons.inj eq).1 ▸ old : Allocated m k.1) (fresh k List.mem_cons_self)
    · exact ih (fun j hj => fresh j (List.mem_cons_of_mem _ hj)) sub

private theorem wasAbove {new gone B} (turn : Turn m x y new gone B)
    (old : Allocated m d) (sub : d :: tail <:+ stackActs y) : d :: tail <:+ stackActs x := by
  unfold stackActs at sub ⊢
  cases turn with
  | same eq | drop eq | joined _ eq => rw [eq] at sub; exact sub
  | push _ _ hx hy _ _ fresh =>
    rw [hy, List.map_append] at sub
    rw [hx]
    exact stripFresh (fun k hk => (fresh k hk).1) old sub
  | link _ _ hx hy =>
    rw [hy] at sub
    rw [hx]
    exact sub
  | pop _ _ hx hy =>
    rw [hy] at sub
    rw [hx, List.map_cons]
    exact sub.trans (List.suffix_cons _ _)
  | discard _ _ _ hy =>
    rw [hy] at sub
    cases sub.subset List.mem_cons_self
  | tail _ _ hx hy _ fresh =>
    rw [hy, List.map_cons] at sub
    rw [hx, List.map_cons]
    rcases List.suffix_cons_iff.mp sub with eq | smaller
    · rw [(List.cons.inj eq).1] at old
      exact (fresh old).elim
    exact smaller.trans (List.suffix_cons _ _)

/-- Preserve the exact tail below an old activation, including the
strand identity. A push only adds frames above this tail. -/
theorem stackBefore (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some u) (old : Allocated m d)
    (hy : y ∈ u.strands) (sub : d :: tail <:+ stackActs y) :
    ∃ x ∈ m.strands, x.id = y.id ∧ d :: tail <:+ stackActs x := by
  have h := struct_reaches reach
  rcases taken h.inv h.nd h.org step with ⟨eq, _⟩ | ⟨x, X, new, gone, B, look, moved, _⟩
  · exact ⟨y, eq ▸ hy, rfl, sub⟩
  rcases moved.strands y hy with eq | ⟨prior, _⟩ | born
  · subst X
    exact ⟨x, List.mem_of_find?_eq_some look, moved.id.symm, wasAbove moved.turn old sub⟩
  · exact ⟨y, prior, rfl, sub⟩
  have fresh := Struct.moved_born moved y born
  have hd := sub.subset List.mem_cons_self
  rw [stackActs, fresh.keys] at hd
  have eq : d = (y.id, 0) := List.mem_singleton.mp hd
  rw [eq] at old
  exact absurd old.2 fresh.fresh

theorem stackEarlier (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m u) (old : Allocated m d)
    (hy : y ∈ u.strands) (sub : d :: tail <:+ stackActs y) :
    ∃ x ∈ m.strands, x.id = y.id ∧ d :: tail <:+ stackActs x := by
  induction path with
  | refl => exact ⟨y, hy, rfl, sub⟩
  | step z v t from_ step _ ih =>
    obtain ⟨w, hw, id, suffix⟩ := ih (reach.tail step)
      (allocated_grows (struct_reaches reach).inv step old) hy
    obtain ⟨x, hx, same, prev⟩ := stackBefore reach step old hw suffix
    exact ⟨x, hx, same.trans id, prev⟩

theorem LowerOnStack.earlier (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m u) (old : Allocated m d) (below : LowerOnStack u a d) :
    LowerOnStack m a d := by
  obtain ⟨y, hy, rest, sub, mem⟩ := below
  obtain ⟨x, hx, _, prior⟩ := stackEarlier reach path old hy sub
  exact ⟨x, hx, rest, prior, mem⟩

theorem LowerOnStack.away (h : Struct m) (below : LowerOnStack m a d) :
    Allocated m a ∧ d ≠ a ∧ ∀ x ∈ m.strands, ∀ f fs, x.frames = f :: fs → a ≠ f.act := by
  obtain ⟨y, hy, rest, sub, mem⟩ := below
  have own : a ∈ owned y := List.mem_append_left _ (sub.subset (List.mem_cons_of_mem _ mem))
  have nd : (stackActs y).Nodup := (List.nodup_append.mp (h.once y hy)).1
  refine ⟨h.allocated hy own, fun eq => (List.nodup_cons.mp (nd.sublist sub.sublist)).1
    (eq.symm ▸ mem), ?_⟩
  intro x hx f fs head eq
  have id := (h.apart y hy x hx a own).1 _ (owned_frame (by rw [head]; exact List.mem_cons_self))
    (congrArg Prod.fst eq)
  have same := SerialSites.nodup_inj h.nd y hy x hx id
  subst y
  have shorter : rest <:+ stackActs x := (List.suffix_cons _ _).trans sub
  have lt := sub.length_le
  have shape : stackActs x = f.act :: (fs.map FrameReach.key).map Prod.fst := by
    rw [stackActs, FrameReach.keys, head]
    rfl
  rw [shape] at nd shorter lt
  have tail := suffix_below shorter (Nat.lt_of_succ_le lt)
  exact (List.nodup_cons.mp nd).1 (tail.subset (eq ▸ mem))

/-- A frame that was already allocated when another was still fresh
cannot later be above it. A push can install many frames at once, so
this comparison deliberately uses different allocation times. -/
theorem olderNotAbove (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m u) (old : Allocated m a) (fresh : ¬ Allocated m d) :
    ¬ LowerOnStack u d a := by
  intro lower
  exact fresh ((lower.earlier reach path old).away (struct_reaches reach)).1

def NoUp (m : Machine SourcePt) : Prop :=
  ∀ a d, LowerOnStack m a d → ∀ n v, m.store.root? (.binding a n) = some v →
    ∀ p ∈ v.places, ∀ i, p.root ≠ .binding d i

theorem NoUp.step (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some u) (rows : RowsStayLocalIn c env u)
    (ih : NoUp m) : NoUp u := by
  intro a d below n v get p mem i root
  have prior := MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows
  have refs := refs_reaches prior reach
  have old := allocatedTargets (Code.entryStart_formed (P := SourcePt) c) prior reach
  have named := placeNamed mem
  rw [root] at named
  have allocated := old.before refs reach step (supplied rows refs reach step (.refl _)) get d i named
  have earlier := below.earlier reach (.step _ _ _ src step (.refl _)) allocated
  obtain ⟨live, ne, away⟩ := earlier.away (struct_reaches reach)
  rcases suppliedBy reach step rows get (fun e => by rw [e] at mem; cases mem) with same |
      ⟨x, f, fs, look, _, head, dest, _⟩
  · exact ih a d earlier n v same p mem i root
  rcases dest with eq | new | loc
  · exact away x (List.mem_of_find?_eq_some look) f fs head eq
  · exact new live
  rcases loc p mem d i root with eq | ⟨_, impossible, _⟩ | ⟨s, hs, k, w, found, q, hq, covers⟩
  · exact ne eq
  · cases impossible
  cases List.mem_singleton.mp hs
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at covers
  exact ih a d earlier k w found q hq i (covers.1.symm.trans root)

theorem noUp (reach : Reaches c env (Machine.start c) m) (rows : RowsStayLocalIn c env m) :
    NoUp m := by
  suffices ∀ {z last : Machine SourcePt}, Reaches c env z last → Reaches c env (Machine.start c) z →
      RowsStayLocalIn c env last → NoUp z → NoUp last by
    apply this reach (.refl _) rows
    rintro a d ⟨y, hy, rest, sub, mem⟩
    cases List.mem_singleton.mp hy
    have le := sub.length_le
    change rest.length + 1 ≤ 1 at le
    cases rest with
    | nil => cases mem
    | cons => simp at le
  intro z last path
  induction path with
  | refl => exact fun _ _ h => h
  | step z t last from_ step rest ih =>
    intro ra localRows h
    exact ih (ra.tail step) localRows (h.step ra step (MemberRestriction.localRows rest localRows))

#print axioms noUp

end Kernel.DescribeProof.MemberStacks
