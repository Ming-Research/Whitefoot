module

public import Whitefoot.DescribeProof.MemberReleases
public import Whitefoot.ConcurrencyProof.ChildQueue

/-!
# Agreement at deferred releases

A release either names the continuing frame's home, precedes the drop
of the activation owning its slot, or releases an object's root. Retain
the order in the queue: an earlier drop cannot justify a later release.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {c : SiteCode} {m u : Machine SourcePt} {x y : Strand SourcePt} {fs : Frames}
  {ps : List Pending} {p : Place} {walk : Owned → List ObjId}

def Owes (fs : Frames) (ps : List Pending) : Prop :=
  ∀ p walk rest, .release p walk :: rest <:+ ps → ∀ a n, p.root = .binding a n →
    a ∈ FrameReach.drops rest ∨
      ∃ f tail, fs = f :: tail ∧ a = homeIn f.point.inside f.act n

theorem Owes.tail {q : Pending} (h : Owes fs (q :: ps)) : Owes fs ps :=
  fun p w rest sub => h p w rest (sub.trans (List.suffix_cons _ _))

theorem Owes.prepend {qs : List Pending} (h : Owes fs ps)
    (objects : ∀ p w, Pending.release p w ∈ qs → ∀ a n, p.root ≠ .binding a n) :
    Owes fs (qs ++ ps) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    intro p w rest sub
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · exact fun a n root => absurd root (objects p w (List.mem_cons.mpr (.inl (List.cons.inj eq).1)) a n)
    · exact ih (fun p w mem => objects p w (List.mem_cons_of_mem _ mem)) p w rest sub

def releasesAt (x : Strand SourcePt) (rel : List (Place × (Owned → List ObjId))) :=
  (rel.map fun (p, w) => (x.reached p, w)).map fun (p, w) => Pending.release p w

theorem Owes.scope {f : Frame SourcePt} (plain : x.reach.redirect = [])
    {rel : List (Place × (Owned → List ObjId))}
    (slots : ∀ e ∈ rel, ∃ n, e.1.root = .binding (homeIn f.point.inside f.act n) n) :
    Owes (f :: fs) (releasesAt x rel) := by
  intro p w rest sub a n root
  obtain ⟨⟨q, d⟩, mem, eq⟩ := List.mem_map.mp (sub.subset List.mem_cons_self)
  cases eq
  obtain ⟨⟨r, v⟩, hr, eq⟩ := List.mem_map.mp mem
  obtain ⟨k, hk⟩ := slots (r, v) hr
  cases eq
  rw [Strand.reached, plain] at root
  obtain ⟨same, rfl⟩ := Root.binding.inj (root.symm.trans hk)
  exact .inr ⟨f, fs, rfl, same⟩

theorem Owes.retiring {a : ActId} (plain : x.reach.redirect = [])
    {rel : List (Place × (Owned → List ObjId))}
    (slots : ∀ e ∈ rel, ∃ n, e.1.root = .binding a n) :
    Owes fs (releasesAt x rel ++ [.drop a]) := by
  induction rel with
  | nil =>
    intro p w rest sub
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · cases eq
    · cases sub.subset List.mem_cons_self
  | cons e rel ih =>
    obtain ⟨q, v⟩ := e
    intro p w rest sub
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · cases eq
      intro d n root
      obtain ⟨k, hk⟩ := slots (q, v) List.mem_cons_self
      rw [Strand.reached, plain] at root
      obtain ⟨rfl, _⟩ := Root.binding.inj (root.symm.trans hk)
      left
      change d ∈ FrameReach.drops (releasesAt x rel ++ [.drop d])
      rw [FrameReach.drops_append]
      exact List.mem_append_right _ List.mem_cons_self
    · exact ih (fun z hz => slots z (List.mem_cons_of_mem _ hz)) p w rest sub

theorem Owes.discard (a : ActId) :
    Owes [] [.release (discardedResultPlace a) walk, .drop a] := by
  intro p w rest sub d n root
  rcases List.suffix_cons_iff.mp sub with eq | sub
  · cases eq
    cases root
    exact .inl List.mem_cons_self
  · cases List.mem_singleton.mp (sub.subset List.mem_cons_self)

theorem Owes.pending {q : Pending} {e : List Effect} (h : Owes x.frames (q :: x.pending))
    (step : pendingStep m x q = .next u e) (found : u.strand? x.id = some y) :
    Owes y.frames y.pending := by
  cases q with
  | release r w =>
    simp only [pendingStep] at step
    split at step
    · rename_i ran
      cases step
      rw [ChildEvents.strand?_setStrand rfl found]
      apply h.tail.prepend
      intro p walk mem
      obtain ⟨_, eq⟩ := ChildEvents.release_pending ran _ mem
      cases eq
    · cases step
  | endOfLife o receiver =>
    simp only [pendingStep] at step
    split at step
    · rename_i ran
      cases step
      rw [ChildEvents.strand?_setStrand rfl found]
      apply h.tail.prepend
      intro p walk mem a n
      unfold endOfLife at ran
      split at ran
      · cases ran
      rename_i ob _
      split at ran
      · cases ran
      cases receiver <;> simp only at ran
      · split at ran
        · cases ran
          cases List.mem_singleton.mp mem
          cases ob.kind <;> simp [ObjKind.root]
        · cases ran
      · repeat' split at ran
        all_goals first | (cases ran; done) | (cases ran; cases mem)
    · cases step
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      rw [ChildEvents.strand?_setStrand rfl found]
      exact h.tail

theorem Located.dropping (h : Located c m) (hx : x ∈ m.strands)
    {a : ActId} (drop : a ∈ FrameReach.drops x.pending) (n : String) :
    historyNames m.historyMembers (.binding a n) = viewNames m.running (.binding a n) := by
  have away : ∀ {d b}, Family m b d → a ≠ d := by
    rintro d b ⟨s, hs, f, hf, rfl, _⟩ eq
    have ids := (h.inv.apart x hx s hs a (List.mem_append_right _ drop)).1 _ (owned_frame hf)
      (congrArg Prod.fst eq)
    have same := SerialSites.nodup_inj h.inv.nd x hx s hs ids
    subst s
    exact (List.nodup_append.mp (h.inv.once x hx)).2.2 _
      (List.mem_map.mpr ⟨FrameReach.key f, List.mem_map_of_mem hf, rfl⟩) _ drop eq.symm
  have trace : ∀ xs : Members, xs ⊆ m.historyMembers → historyNames xs (.binding a n) = .binding a n := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons z zs ih =>
      intro sub
      obtain ⟨self, owner, home⟩ := h.historyFamily (sub List.mem_cons_self) n
      change historyNames zs (z.2.asBase z.1 (.binding a n)) = _
      simp only [MemberAt.asBase, away self, away owner, away home, or_self, ↓reduceIte]
      exact ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
  rw [trace _ (fun _ h => h)]
  suffices ∀ xs : Members, xs ⊆ m.running → viewNames xs (.binding a n) = .binding a n from
    (this _ (fun _ h => h)).symm
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons z zs ih =>
    intro sub
    obtain ⟨base, home⟩ := h.family (sub List.mem_cons_self)
    change viewNames zs (z.2.exchange z.1 (.binding a n)) = _
    simp only [MemberAt.exchange, swapOwner, away base, away (home n), ↓reduceIte]
    exact ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))

theorem Located.queuedRelease (h : Located c m) (hx : x ∈ m.strands)
    (queue : Owes x.frames x.pending) (head : x.pending = .release p walk :: ps) :
    Kernel.release walk m.asSource x.id (p.renamed (viewNames m.running)) =
      (Kernel.release walk m x.id p).map fun z =>
        (z.1.named (viewNames m.running) (m.readEvent m.historyMembers), z.2) := by
  apply release_asSource
  cases root : p.root with
  | binding a n =>
    rcases queue p walk ps (by rw [head]; exact List.suffix_refl _) a n root with drop | ⟨f, tail, top, rfl⟩
    · exact h.dropping hx (by rw [head]; exact drop) n
    · exact h.agree hx top n
  | _ =>
    generalize m.historyMembers = xs
    generalize m.running = ys
    induction xs with
    | cons z zs ih => exact ih
    | nil =>
      induction ys with
      | cons z zs ih => exact ih
      | nil => rfl

#print axioms Located.queuedRelease
#print axioms Owes.pending

end Kernel.DescribeProof.MemberStacks
