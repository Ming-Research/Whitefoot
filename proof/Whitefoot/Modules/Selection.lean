import Whitefoot.Modules.Graph

/-! # Package and row closure of a successfully formed graph -/

namespace Kernel.Modules.Selection

variable {p : Program} {w : Walk} {d : DirId}

theorem bind_ok {α β : Type} {x : Formed α} {k : α → Formed β} {b : β}
    (h : x >>= k = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | reject _ | input _ => contradiction

/-! ## The package walk

Each stack frame records the already visited bindings of its graph. For
a name it has not visited yet the same lookup starts at the remaining
bindings. Every recorded destination is already in the package order. -/

private def pending (p : Program) (d : DirId) (bs : List Binding) (n : String) : Option DirId :=
  match bs.find? (·.name == n) with
  | none => none
  | some b => match reach p d b with
    | .ok t => some t
    | _ => none

private def Visited (p : Program) (ds : List DirId) (d : DirId) (bs : List (String × DirId)) : Prop :=
  ∀ n t, bs.lookup n = some t → p.boundPackage d n = some t ∧ t ∈ ds

private def FrameOk (p : Program) (ds : List DirId) (f : Frame) : Prop :=
  Visited p ds f.dir f.reached ∧
  ∀ n, f.reached.lookup n = none → p.boundPackage f.dir n = pending p f.dir f.rest n

private def WalkOk (p : Program) (w : Walk) : Prop :=
  ∀ d bs, (d, bs) ∈ w.binds → Visited p w.order d bs

private theorem fresh {f : Frame} (h : openGraph p d = .ok f) (ds : List DirId) :
    FrameOk p ds f := by
  unfold openGraph at h
  split at h
  · contradiction
  next g hg =>
    split at h
    · contradiction
    · cases h
      constructor
      · intro n t e
        contradiction
      · intro n _
        simp only [Program.boundPackage, Program.graphAt, hg, Option.getD_some, pending]

private theorem lookup_snoc (bs : List (String × DirId)) (n x : String) (t : DirId) :
    (bs ++ [(x, t)]).lookup n =
      match bs.lookup n with
      | some u => some u
      | none => if x == n then some t else none := by
  induction bs with
  | nil => simp [List.lookup, beq_comm]
  | cons b bs ih =>
    simp only [List.cons_append, List.lookup_cons]
    split <;> simp_all

private theorem advance {ds ds' : List DirId} {b : Binding} {bs : List Binding}
    {rs : List (String × DirId)} {t : DirId}
    (hf : FrameOk p ds ⟨d, b :: bs, rs⟩) (hr : reach p d b = .ok t)
    (inc : ∀ x ∈ ds, x ∈ ds') (ht : t ∈ ds') :
    FrameOk p ds' ⟨d, bs, rs ++ [(b.name, t)]⟩ := by
  have step (n : String) (hn : rs.lookup n = none) :
      p.boundPackage d n = if b.name == n then some t else pending p d bs n := by
    have e := hf.2 n hn
    change p.boundPackage d n = pending p d (b :: bs) n at e
    cases he : b.name == n <;> simpa [pending, List.find?, he, hr] using e
  constructor
  · intro n u e
    change (rs ++ [(b.name, t)]).lookup n = some u at e
    rw [lookup_snoc] at e
    cases hn : rs.lookup n with
    | some v =>
      have hv : v = u := by simpa [hn] using e
      subst v
      exact ⟨(hf.1 n u hn).1, inc _ (hf.1 n u hn).2⟩
    | none =>
      cases he : b.name == n <;> simp [hn, he] at e
      subst u
      exact ⟨by simpa [he] using step n hn, ht⟩
  · intro n e
    change (rs ++ [(b.name, t)]).lookup n = none at e
    rw [lookup_snoc] at e
    cases hn : rs.lookup n with
    | some v => simp [hn] at e
    | none =>
      cases he : b.name == n
      · simpa [he] using step n hn
      · simp [hn, he] at e

private theorem loop_ok {fuel : Nat} {stack : List Frame} {v : Walk}
    (h : walkLoop p fuel stack w = .ok v) (hw : WalkOk p w)
    (hs : ∀ f ∈ stack, FrameOk p w.order f) :
    WalkOk p v ∧ ∀ x ∈ w.order, x ∈ v.order := by
  induction fuel generalizing stack w with
  | zero =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨hw, fun _ hx => hx⟩
    | cons => simp [walkLoop] at h
  | succ fuel ih =>
    cases stack with
    | nil => simp only [walkLoop, Formed.ok.injEq] at h; subst v; exact ⟨hw, fun _ hx => hx⟩
    | cons f fs =>
      obtain ⟨d, rest, rs⟩ := f
      have hf := hs _ (List.mem_cons_self ..)
      have tail : ∀ g ∈ fs, FrameOk p w.order g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
      cases rest with
      | nil =>
        simp only [walkLoop] at h
        refine ih h ?_ tail
        intro a bs hab
        simp only [List.mem_append, List.mem_singleton] at hab
        rcases hab with hab | hab
        · exact hw a bs hab
        · cases hab; exact hf.1
      | cons b bs =>
        simp only [walkLoop] at h
        split at h
        · contradiction
        · contradiction
        next t ht =>
          split at h
          · contradiction
          split at h
          · contradiction
          split at h
          next seen =>
            refine ih h hw ?_
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact advance hf ht (fun _ hx => hx) (List.contains_iff_mem.mp seen)
            · exact tail g hg
          next =>
            split at h
            next g hg =>
              have inc : ∀ x ∈ w.order, x ∈ w.order ++ [t] :=
                fun _ hx => List.mem_append.mpr (Or.inl hx)
              have lift {a : DirId} {l : List (String × DirId)} (hv : Visited p w.order a l) :
                  Visited p (w.order ++ [t]) a l :=
                fun n u e => ⟨(hv n u e).1, inc _ (hv n u e).2⟩
              obtain ⟨ok, ext⟩ := ih h (fun a l hl => lift (hw a l hl)) (by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz
                · exact fresh hg _
                rcases List.mem_cons.mp hz with rfl | hz
                · exact advance hf ht inc (by simp)
                · exact ⟨lift (tail z hz).1, (tail z hz).2⟩)
              exact ⟨ok, fun x hx => ext x (inc x hx)⟩
            · contradiction
            · contradiction

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {x : α} {y : β} (h : xs.lookup x = some y) : (x, y) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨u, v⟩
    by_cases e : u = x
    · subst u; simp [List.lookup] at h; subst v; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, e, Ne.symm e] using h))

private theorem bound_ok (hw : WalkOk p w) {n : String} {t : DirId} (h : w.bound d n = some t) :
    p.boundPackage d n = some t ∧ t ∈ w.order := by
  unfold Walk.bound at h
  cases e : w.binds.lookup d with
  | none => simp [e, List.lookup] at h
  | some bs => exact hw d bs (lookup_mem e) n t (by simpa [e] using h)

private theorem walk_ok (h : walk p d = .ok w) : WalkOk p w ∧ d ∈ w.order ∧
    (d = p.stdRoot → (p.graphAt d).bindings = []) := by
  unfold walk at h
  obtain ⟨f, hf, hl⟩ := bind_ok h
  obtain ⟨ok, inc⟩ := loop_ok hl (by intro a l hm; contradiction)
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact fresh hf _)
  refine ⟨ok, inc d (by simp), ?_⟩
  intro hd
  unfold openGraph at hf
  split at hf
  · contradiction
  next g hg =>
    simp only [Program.graphAt, hg, Option.getD_some]
    cases he : g.bindings with
    | nil => rfl
    | cons b bs => simp [formFailure, hd, he] at hf

private theorem no_failure {α β : Type} {xs : List α} {f : α → Option β}
    (h : xs.findSome? f = none) : ∀ a ∈ xs, f a = none := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases ha : f a <;> simp [List.findSome?, ha] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih h b hb

theorem graph_ok (h : graphFormation p d = .ok w) :
    d ∈ w.order ∧ (d = p.stdRoot → (p.graphAt d).bindings = []) ∧
    (∀ a ∈ w.order, rowsFailure p w a (p.graphAt a).rows [] = none) ∧
    ∀ a n t, w.bound a n = some t → p.boundPackage a n = some t ∧ t ∈ w.order := by
  unfold graphFormation at h
  obtain ⟨v, hv, he⟩ := bind_ok h
  obtain ⟨ok, hm, std⟩ := walk_ok hv
  dsimp only at he
  split at he
  · contradiction
  next hn =>
    change Formed.ok v = Formed.ok w at he
    cases he
    refine ⟨hm, std, ?_, fun _ _ _ h => bound_ok ok h⟩
    intro a ha
    have h := no_failure hn a ha
    dsimp only at h
    split at h
    · contradiction
    · assumption

end Kernel.Modules.Selection
