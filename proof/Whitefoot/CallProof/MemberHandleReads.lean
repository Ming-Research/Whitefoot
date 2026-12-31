module

public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.CallProof.MemberLengths

/-! # Following a frozen handle back to its mutable holder [EXEC-2, PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y v s : StrandId} {k l : MemberKey} {a : Access} {x : ActId} {q : Place}

/-- The holder is either private to the member or was written by it
after the launch. Keep the physical write, even for a nested member. -/
def StoredBy (ms : Nat → Machine SourcePt) (j t : Nat) (v : StrandId) (q : Place) : Prop :=
  OwnRoot v q.root ∨ ∃ u m z w d, j < u ∧ u < t ∧ v <+: z ∧
    MadeAt ms u m z w d ∧ d.kind = .write ∧ d.place.covers q = true

theorem StoredBy.mono (h : StoredBy ms j t v q) {u : Nat} (le : t ≤ u) :
    StoredBy ms j u v q := by
  rcases h with own | ⟨w, m, z, b, d, jw, wt, rest⟩
  · exact .inl own
  exact .inr ⟨w, m, z, b, d, jw, Nat.lt_of_lt_of_le wt le, rest⟩

/-- Putting a handle into a new activation needs no recorded write.
The strand that allocated it owns its bindings. -/
theorem StoredBy.put (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    {src : StepSource} (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (lookup : (ms t).strand? src.concerns = some st) (under : v <+: src.concerns)
    {o : ObjId} (put : (ms t).puts (ms (t + 1)) src o (.place q) = true) :
    StoredBy ms j (t + 1) v q := by
  have reach := run.started (Nat.le_of_lt lt)
  simp only [Machine.puts, Bool.or_eq_true] at put
  rcases put with acc | root
  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp acc
    cases kind : e.kind with
    | access d =>
      simp only [kind, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨i, low, seen⟩ := HandleOrder.step_index he
      have event : AtTurn ms t i e := ⟨low, seen⟩
      obtain ⟨m, w, _, made, _⟩ := event.made run lt kind
      rw [(cause reach step made.listed).1] at under
      exact .inr ⟨t, m, e.strand, w, d, jt, Nat.lt_succ_self _, under, made, ok⟩
    | _ => simp [kind] at ok
  · cases eq : q.root with
    | binding act name =>
      simp [eq] at root
      have owner := changed_act (x := act) reach step lookup (fun h => root.1 (h.mpr root.2))
      left
      rw [eq]
      exact List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans under owner)
    | _ => simp [eq] at root

/-- An external write cannot account for a handle stored inside a
frozen value. Such a write would require a mutable root. -/
theorem StoredBy.immutable (h : StoredBy ms j t v q)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (root : q.root.immutableB = true) : OwnRoot v q.root := by
  rcases h with own | ⟨u, m, z, w, d, ju, ut, vz, made, kind, cov⟩
  · exact own
  have write : d.writes = true := by simp [Access.writes, kind]
  have named : ¬ OwnRelease (ms u) z d := fun h => by cases kind.symm.trans h.1
  have layer := (history u m (.inl ut) z w d made write named).2 _ _ _ _ _ _ _ _ V ju free vz
  have same := (ov_covers_iff.mp cov).1
  rw [same]
  apply Classical.byContradiction
  intro outside
  have changeable := layer.actual.notImmutable outside write
  rw [← same, root] at changeable
  cases changeable

theorem StoredBy.frozen (h : StoredBy ms j t v q)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    {o : ObjId} (root : q.root = .frozen o) : v <+: o.1 := by
  suffices OwnRoot v q.root by
    rw [root] at this
    exact List.isPrefixOf_iff_prefix.mp this
  exact h.immutable history V free (by rw [root]; rfl)

theorem MemberInputs.holder_apart (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (acts : ActsAt ms t s)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (ne : v ≠ y) (ys : y <+: s) (free : ¬ Race (ms j).trace)
    {b : Access} (read : ListedAt view.views (physical c view.views (launchDenotes view)) (ms p) (ms j) g y k b)
    (over : b.place.covers q = true) (stored : StoredBy ms j t v q) : False := by
  have diff : k.index ≠ l.index := fun eq => ne (by rw [V.id, L.id, eq])
  rcases stored with own | ⟨u, m, z, w, d, ju, ut, vz, prior, kind, cov⟩
  · have leftMem := members_of_reaches (run.started L.begins.lt)
      (run.reaches L.begins.lt (Nat.le_refl _)) L.begins.listed
    have rightMem := members_of_reaches (run.started V.begins.lt)
      (run.reaches V.begins.lt (Nat.le_refl _)) V.begins.listed
    obtain ⟨_, _, left, right⟩ := LaunchAccesses.sharedLaunch (run.started (Nat.le_refl _))
      leftMem rightMem L.begins.taken V.begins.taken (L.origin.trans V.origin.symm) (L.count.trans V.count.symm)
    rw [(ov_covers_iff.mp over).1] at own
    exact Ordinary.notOtherRoot left right diff read rightMem own
  have distinct : z ≠ s := by
    intro eq
    rw [eq] at vz
    have len : v.length = y.length := by rw [L.id, V.id]; simp
    exact ne (Lineage.equal (Lineage.shorter vz ys (Nat.le_of_eq len)) (Nat.le_of_eq len.symm))
  have clear := cut.before_other run lt ut acts prior distinct (Nat.le_refl u)
  have write : d.writes = true := by simp [Access.writes, kind]
  have named : ¬ OwnRelease (ms u) z d := fun h => by cases kind.symm.trans h.1
  have actual := (history u m (.inl ut) z w d prior write named).2 _ _ _ _ _ _ _ _ V ju free vz
  obtain ⟨_, _, event, access, strand⟩ := turn_of_made prior
  have W := I.redirects.writer run V ju (Nat.lt_trans ut lt) clear event access (by rw [strand]; exact vz)
  have launch : LaunchingAt c env (ms j) g :=
    ⟨run.started (Nat.le_of_lt L.begins.lt), free, _, _, _, _, L.site⟩
  have apart := listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) L V diff read actual.actual write
  have impossible := ov_apart_of_covers apart over cov
  simp [Place.overlaps, ov_covers_refl] at impossible

/-- The exact holder under a frozen link points to another object
of this member. The chain ends in a mutable binding or state, or at an object
that a route keeps, which is this member's as well. -/
theorem selection_source {kept : ObjId → Prop}
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (V : MemberLaunch c env ms p j st g members cells next v l) (free : ¬ Race (ms j).trace)
    (holders : ∀ i : ObjId, v <+: i.1 → (ms t).liveAt i = true →
      ∀ q, (ms t).heldAt i (.place q) = true → StoredBy ms j t v q)
    {z : Strand SourcePt} {f : Frame SourcePt} {source : Place → Prop} {o : ObjId}
    (sel : SelectsHandle kept (ms t).store z f source o)
    (links : ∀ q i, source q → q.root = .frozen i → (ms t).liveAt i = true) :
    (ms t).liveAt o = true → v <+: o.1 →
      (∃ q, source q ∧ q.root.immutableB = false ∧ (∀ w, q.root ≠ .word w) ∧
        ∃ d, q.covers d = true ∧ StoredBy ms j t v d) ∨ ∃ i, kept i ∧ v <+: i.1 := by
  induction sel with
  | @selected q h i from_ _ get has root =>
    intro live own
    obtain ⟨d, cov, held⟩ := HandlePlaces.handle_place get has
    have plain : q.root.immutableB = false := by
      rcases root with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> rw [eq] <;> rfl
    have noWord : ∀ w, q.root ≠ .word w := by
      intro w
      rcases root with ⟨_, _, eq⟩ | ⟨_, eq, _⟩ <;> rw [eq] <;> simp
    exact .inl ⟨q, from_, plain, noWord, d, cov, holders i own live d held⟩
  | @frozen u q h i _ from_ root get has ih =>
    intro live own
    obtain ⟨d, cov, held⟩ := HandlePlaces.handle_place get has
    exact ih (links q u from_ root) ((holders i own live d held).frozen history V free
      ((ov_covers_iff.mp cov).1.trans root))
  | @field u q h i here _ root get has =>
    intro live own
    obtain ⟨d, cov, held⟩ := HandlePlaces.handle_place get has
    exact .inr ⟨u, here, (holders i own live d held).frozen history V free
      ((ov_covers_iff.mp cov).1.trans root)⟩

/-- Only the mutable source needs a read witness. At every frozen link,
the exact handle place determines the owner of the next object. -/
theorem MemberInputs.selection_apart (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (acts : ActsAt ms t s)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (ne : v ≠ y) (ys : y <+: s) (free : ¬ Race (ms j).trace)
    (holders : ∀ i : ObjId, v <+: i.1 → (ms t).liveAt i = true →
      ∀ q, (ms t).heldAt i (.place q) = true → StoredBy ms j t v q)
    {z : Strand SourcePt} {f : Frame SourcePt} {source : Place → Prop} {o : ObjId}
    {kept : ObjId → Prop} (sel : SelectsHandle kept (ms t).store z f source o)
    (away : ∀ i, kept i → ¬ v <+: i.1)
    (reads : ∀ q, source q → q.root.immutableB = false →
      ∃ b : Access, b.place.covers q = true ∧
        ListedAt view.views (physical c view.views (launchDenotes view)) (ms p) (ms j) g y k b)
    (links : ∀ q i, source q → q.root = .frozen i → (ms t).liveAt i = true) :
    (ms t).liveAt o = true → ¬ v <+: o.1 := by
  intro live own
  rcases selection_source history V free holders sel links live own with
    ⟨q, from_, plain, _, d, cov, stored⟩ | ⟨i, here, below⟩
  case inr => exact away i here below
  obtain ⟨b, over, read⟩ := reads q from_ plain
  exact I.holder_apart run cut lt acts history L V ne ys free read (ov_covers_trans over cov) stored

#print axioms MemberInputs.selection_apart

end Kernel.CallProof
