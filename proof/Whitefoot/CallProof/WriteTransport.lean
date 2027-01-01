module

public import Whitefoot.CallProof.MemberInherited
public import Whitefoot.CallProof.WriteCopies
public import Whitefoot.CallProof.WriteCover

/-! # Transport the chosen contribution and its physical path [PAR-1, PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {T Q : Type}

/-- Keep the key and original selection fixed. The inherited branch uses
the misses of this launch to check *every* entry sharing the key. -/
theorem MemberLaunch.selected_write [DecidableEq T] {view : LaunchReading SourcePt Q T}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (names : CellsAtLaunch c env view) (clear : ¬ Race (ms j).trace)
    {key : Q} {original logical actual : Place}
    (selection : launchDenotes view (ms j) g k.index key original)
    (covers : original.covers logical = true)
    (route : (actual = logical ∧ ¬ CopyRoot actual.root) ∨
      (CopyRoot actual.root ∧ logical.outsideCopies = true ∧ logical.root.isFrozen = false ∧
        actual = logical.redirectBy st.redirect ∧
        ∀ cell ∈ cells, cell.places.covers logical ≠ true)) :
    ∃ q, Physical.Image st.redirect (Physical.Ordinary (view.views g.point) cells.length k.index key)
        original q ∧ q.covers actual = true ∧ q.path = original.path ∧
      physical c view.views (launchDenotes view) (ms j) g k.index key q := by
  have reach := L.begins.begins.running.1
  have mem := List.mem_of_find?_eq_some L.site.1
  suffices ∃ q, Physical.Image st.redirect
      (Physical.Ordinary (view.views g.point) cells.length k.index key) original q ∧
      q.covers actual = true ∧ q.path = original.path by
    obtain ⟨q, image, hit, same⟩ := this
    refine ⟨q, image, hit, same, original, selection, ?_⟩
    rw [starterRedirect_at reach L.site, cellCount_at L.site]
    exact image
  rcases route with ⟨rfl, plain⟩ | ⟨copy, outside, unfrozen, eq, misses⟩
  · exact ⟨original, .plain (by rw [← (ov_covers_iff.mp covers).1]; exact plain), covers, rfl⟩
  have ordinary := L.missed_key names clear misses selection covers
  rw [cellCount_at L.site] at ordinary
  rw [eq] at copy ⊢
  exact listed_image (whole_redirects reach st mem)
    (.copy ordinary (copy_origins reach st mem).valid logical covers outside copy unfrozen)

open RowKept

/-- A same-root transition need not preserve other activations. Carry
the parents and last position separately from activation existence. -/
theorem protected_exists {A : Place → Option Held → Prop} {q : Place} {S U : Store}
    (edits : FrameStep.Edits A q.root S U)
    (safe : ∀ b w, A b w → b.root = q.root → Protected b q)
    (old : S.placeExists q = true) (live : U.rootExists q.root = true) :
    U.placeExists q = true := by
  let parts (s : Store) := (List.range q.path.length).all fun i => s.holds ⟨q.root, q.path.take i⟩
  have kept : parts U = parts S ∧ lastPart U q = lastPart S q := by
    clear live old
    induction edits with
    | refl => exact ⟨rfl, rfl⟩
    | same _ eq ih =>
      rw [← ih.1, ← ih.2]
      simp only [parts, Store.holds, lastPart, Store.get?, eq, and_self]
    | @put v w b value _ prior root put ih =>
      have edit : Edit v w b := .inr ⟨value, put⟩
      have protect := safe _ _ prior root
      refine ⟨Eq.trans ?_ ih.1, (edit.last protect).trans ih.2⟩
      unfold parts
      apply own_all_congr
      intro i hi
      have lt := List.mem_range.mp hi
      exact (edit.head (protect ⟨q.root, q.path.take i⟩
        (ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩) (by simp; omega))).present.symm
  change (U.rootExists q.root && parts U && lastPart U q) = true
  change (S.rootExists q.root && parts S && lastPart S q) = true at old
  simp only [Bool.and_eq_true] at old ⊢
  exact ⟨⟨live, kept.1.trans old.1.2⟩, kept.2.trans old.2⟩

/-- The judgment at a physical position checks existence even for
a final slot. A vacant whole binding still needs a declaration. -/
def PositionTyped (tc : TypeCells T) (S : Store) (q : Place) (root selected : Option T) : Prop :=
  S.placeExists q = true ∧ ∃ ty u, root = some ty ∧ selected = some u ∧
    ((q.path = [] ∧ ty = u) ∨ ∃ v, S.root? q.root = some (.owned v) ∧ ConcretePath tc ty v q.path selected)

theorem PositionTyped.keep {tc : TypeCells T} {A : Place → Option Held → Prop}
    {q : Place} {S U : Store} {root selected : Option T}
    (old : PositionTyped tc S q root selected)
    (edits : FrameStep.Edits A q.root S U)
    (safe : ∀ b w, A b w → b.root = q.root → Protected b q)
    (live : U.rootExists q.root = true) :
    PositionTyped tc U q root selected := by
  obtain ⟨exists_, ty, u, rfl, rfl, how⟩ := old
  have now := protected_exists edits safe exists_ live
  refine ⟨now, ty, u, rfl, rfl, ?_⟩
  rcases how with whole | ⟨v, held, typed⟩
  · exact .inl whole
  cases path : q.path with
  | nil =>
    rcases typed.project with part | ⟨_, _, _, _, shape, _⟩
    · exact .inl ⟨rfl, Option.some.inj (by simpa only [path, typeAtPath] using part)⟩
    · simp [path] at shape
  | cons i rest =>
    have owned : ∃ w, U.root? q.root = some (.owned w) := by
      clear live now
      induction edits with
      | refl => exact ⟨v, held⟩
      | same _ eq ih => rwa [eq]
      | @put b u r val _ prior root put ih =>
        obtain ⟨w, prev⟩ := ih
        have edit : Edit b u r := .inr ⟨val, put⟩
        have head := edit.head (safe _ _ prior root ⟨q.root, []⟩
          (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩) (by simp [path]))
        change SameHead (b.root? q.root) (u.root? q.root) at head
        rw [prev] at head
        generalize u.root? q.root = h at head ⊢
        cases head <;> exact ⟨_, rfl⟩
    obtain ⟨w, new⟩ := owned
    have kept := protected_type edits safe held new typed.project
    rw [path] at kept
    refine .inr ⟨w, new, u, rfl, ?_⟩
    rcases kept with part | ⟨word, desc⟩
    · exact .inl part
    · exact .inr ⟨Option.some.inj word, desc⟩

/-- The projection of the common induction needed for a particular write.
Its lower bound remains the launch even after a defining installation. -/
def CoverWriters (ms : Nat → Machine SourcePt) (j t n : Nat) (y : StrandId) (a : Access) : Prop :=
  ∀ i h z x e, j < i → Precedes i h t n → MadeAt ms i h z x e →
    e.writes = true → e.place.covers a.place = true → ¬ OwnRelease (ms i) z e ∧ y <+: z

theorem CoverWriters.restrict {d u m : Nat} {z : StrandId} {x : ActId} {a b : Access}
    (writers : CoverWriters ms j t n y a) (hit : CoveringWrite ms d t n y a u m z x b) :
    CoverWriters ms j u m y b := by
  intro i h v w e after before made write covers
  have bound := hit.within
  have prior : Precedes i h t n := by unfold Precedes at before ⊢; omega
  exact writers i h v w e after prior made write (ov_covers_trans covers hit.cover)

theorem CoverWriters.exclude {i h : Nat} {z : StrandId} {x : ActId} {a e : Access}
    (writers : CoverWriters ms j t n y a) (fresh : FreshIn ms j t n y a)
    (after : j < i) (prior : Precedes i h t n) (made : MadeAt ms i h z x e)
    (write : e.writes = true) (covers : e.place.covers a.place = true) : False := by
  obtain ⟨program, below⟩ := writers i h z x e after prior made write covers
  exact fresh ⟨i, h, z, x, e, after, prior, made, write, program, below, covers⟩

/-- Emptiness after the launch step survives until a fresh installation.
This needs freshness from the launch, never just from a suffix. -/
theorem CoverWriters.empty {a : Access} (writers : CoverWriters ms j t n y a)
    (fresh : FreshIn ms j t n y a) (run : RunTo c env ms p) (after : j < t) (lt : t < p)
    (active : ∀ act name, a.place.root = .binding act name →
      act ∈ (ms (j + 1)).store.acts ∧ act ∈ (ms t).store.acts)
    (empty : (ms (j + 1)).store.root? a.place.root = none) :
    (ms t).store.root? a.place.root = none := by
  apply empty_before_definition (prior_edits run after lt active) empty
  intro i h z x e lo hi made write root path
  exact writers.exclude fresh lo (.inl hi) made write
    (ov_covers_iff.mpr ⟨root.symm, by rw [path]; exact List.nil_prefix⟩)

/-- Writer attribution is for the original launch j. Only the minimum
and edits start after the completed installation d. -/
theorem after_installation {d : Nat} {a b : Access} {q : Place} {tc : TypeCells T}
    {root selected : Option T} (run : RunTo c env ms p) (start : j ≤ d) (later : d < t) (lt : t < p)
    (active : ∀ i, d < i → i ≤ t → q.root.inLifetime (ms i))
    (writers : CoverWriters ms j t n y a)
    (shortest : ∀ i h z x e, CoveringWrite ms d t n y a i h z x e →
      b.place.path.length ≤ e.place.path.length)
    (covers : q.covers b.place = true) (hit : b.place.covers a.place = true)
    (installed : PositionTyped tc (ms (d + 1)).store q root selected) :
    PositionTyped tc (ms t).store q root selected := by
  have edits := prior_edits (r := q.root) run later lt fun act name eq => by
    have first := active (d + 1) (Nat.lt_succ_self _) later
    have last := active t later (Nat.le_refl _)
    rw [eq] at first last
    exact ⟨first, last⟩
  apply installed.keep edits
  · intro r w put _
    exact shortest_protects shortest covers hit
      (fun i h z x e lo hi => writers i h z x e (Nat.lt_of_le_of_lt start lo) (.inl hi)) put
  · have last := active t later (Nat.le_refl _)
    cases eq : q.root with
    | binding act name =>
      rw [eq] at last
      change act ∈ (ms t).store.acts at last
      simpa [Store.rootExists] using last
    | _ => rfl

#print axioms CoverWriters.restrict
#print axioms CoverWriters.empty
#print axioms after_installation
#print axioms MemberLaunch.selected_write
#print axioms PositionTyped.keep

end Kernel.CallProof
