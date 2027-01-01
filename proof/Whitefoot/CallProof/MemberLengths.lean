module

public import Whitefoot.CallProof.MemberTouches
public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.StepKeeps
public import Whitefoot.ConcurrencyProof.StepSquare

/-! # A change of length in a sibling's step [EFF-1, PAR-4] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}
  {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A changed activation belongs to the strand, including a child whose
copies it is merging. This excludes the other case of FrameWrites. -/
theorem changed_act {m m' : Machine SourcePt} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (lookup : m.strand? src.concerns = some st)
    (diff : ¬ (x ∈ m.store.acts ↔ x ∈ m'.store.acts)) : src.concerns <+: x.1 := by
  have here := StrandOrigins.everyone reach _ _ lookup
  have own := (here.origin (FrameStep.inv_reaches reach (FrameStep.inv_start c)) lookup).under
  rcases IndependentReads.compares step lookup (StepSquare.stepActs_of_changed diff) with
    held | ⟨_, i, hi, rfl⟩ | ⟨eq, _⟩ | ⟨i, _, _, rfl⟩
  · exact (here.owner _ held).under
  · obtain ⟨o, h, rfl, parent⟩ := (StepKeeps.sound reach _ _ lookup).kids i (List.mem_append_right _ hi)
    exact ov_prefix_trans parent.under ⟨[h], rfl⟩
  · rw [eq]
    exact own
  · exact ov_prefix_trans own ⟨[i], rfl⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The value and three descriptor words suffice even for a segment,
whose extent is computed from the value itself. -/
theorem storage_unchanged {tc : TypeCells T} {S S' : Store} {w : Place}
    (value : S'.get? w = S.get? w)
    (len : S'.get? (w.below [Layout.len]) = S.get? (w.below [Layout.len]))
    (head : S'.get? (w.below [Layout.head]) = S.get? (w.below [Layout.head]))
    (cap : S'.get? (w.below [Layout.cap]) = S.get? (w.below [Layout.cap])) :
    Store.KeepsStorage tc S S' w := by
  have same : descriptor S' w = descriptor S w := by
    unfold descriptor wordAt
    rw [len, head, cap]
  refine ⟨fun n h c before => ⟨n, same.trans before, Nat.le_refl _, id⟩,
    fun k t ps before => ⟨k, t, ps, value.trans before⟩, ?_, fun _ before => value.trans before⟩
  intro t i v v' before after
  rw [value, before] at after
  cases after
  rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The event that changed the storage may be a consumption or a
descriptor write. It need not be the contribution that names it.
A membership change instead places the root below the acting member. -/
theorem MemberLaunch.changed_storage {tc : TypeCells T} {w : Place}
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) {src : StepSource} (step : stepAt c env (ms t) src = some (ms (t + 1)))
    {actor : Strand SourcePt} (look : (ms t).strand? src.concerns = some actor)
    (under : y <+: src.concerns)
    (changed : ¬ Store.KeepsStorage tc (ms t).store (ms (t + 1)).store w) :
    (∃ d name, w.root = .binding d name ∧ y <+: d.1) ∨
    (¬ Race (ms j).trace ∧ ∃ n x a q, MadeAt ms t n src.concerns x a ∧ a.writes = true ∧
      q ∈ [w, w.below [Layout.len], w.below [Layout.head], w.below [Layout.cap]] ∧
      a.place.overlaps q = true) := by
  have reach := run.started (Nat.le_of_lt lt)
  have touched : ∃ q ∈ [w, w.below [Layout.len], w.below [Layout.head], w.below [Layout.cap]],
      (ms (t + 1)).store.get? q ≠ (ms t).store.get? q := by
    apply Classical.byContradiction
    intro none
    have same : ∀ q ∈ [w, w.below [Layout.len], w.below [Layout.head], w.below [Layout.cap]],
        (ms (t + 1)).store.get? q = (ms t).store.get? q :=
      fun q mem => Classical.byContradiction fun diff => none ⟨q, mem, diff⟩
    exact changed (storage_unchanged (same _ (by simp)) (same _ (by simp))
      (same _ (by simp)) (same _ (by simp)))
  obtain ⟨q, mem, diff⟩ := touched
  rcases frameWrites _ _ c env _ _ src q reach step diff with
    ⟨e, event, a, kind, write, overlap⟩ | ⟨d, name, root, acts⟩
  · obtain ⟨n, listed⟩ := event_access event kind
    obtain ⟨eq, live, _⟩ := cause reach step listed
    obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
    obtain ⟨x, hx⟩ := active_actor reach look (move.adds.active _ _ rfl look)
    rw [← eq] at listed
    have made : MadeAt ms t n src.concerns x a := ⟨listed, actor, look, hx⟩
    exact .inr ⟨L.free_of_descendant run cut lt made under, n, x, a, q, made, write, mem, overlap⟩
  · have same : q.root = w.root := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> rfl
    exact .inl ⟨d, name, same.symm.trans root, ov_prefix_trans under (changed_act reach step look acts)⟩

#print axioms MemberLaunch.changed_storage

/-- The slot write locates the sibling. A different access of that same
step may have written the length. Use its own history entry and its own
physical write witness against the companion length path. -/
theorem MemberInputs.length_kept (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (free : ¬ Race (ms j).trace) (external : ∀ v l,
      MemberLaunch c env ms p j st g members cells next v l → k.index ≠ l.index → ¬ OwnRoot v a.place.root)
    {u : Nat} {w : Place} (after : j < u) (less : u < t)
    (touched : Touched ms u (u + 1) 0 a.place) (covers : w.covers a.place = true)
    (safe : ¬ Touched ms u (u + 1) 0 w)
    (length : ∃ b : Access, b.place.covers (w.below [Layout.len]) = true ∧
      ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k b) :
    wordAt (ms u).store w Layout.len = wordAt (ms (u + 1)).store w Layout.len := by
  obtain ⟨m, z, act, d, prior, writes, over⟩ := single_touch touched
  obtain ⟨_, v, l, V, ne, vz, _, _⟩ := I.sibling_write run cut lt made named history L fresh outer
    from_ passed refers after less prior writes over
  have distinct : z ≠ s := by
    intro eq
    rw [eq] at vz
    have len : v.length = y.length := by rw [L.id, V.id]; simp
    have same := Lineage.equal (Lineage.shorter vz ys (Nat.le_of_eq len)) (Nat.le_of_eq len.symm)
    rw [same] at V
    exact ne (congrArg MemberKey.index (L.same run V).2.2.2.2.2.2.symm)
  have pre := cut.before_other run lt less (acts_of_made made) prior distinct (Nat.le_refl u)
  have bound := Nat.lt_trans less lt
  obtain ⟨src, step⟩ := run.2 u bound
  have reach := run.started (Nat.le_of_lt bound)
  have strand := (cause reach step prior.listed).1
  suffices same : (ms (u + 1)).store.get? (w.below [Layout.len]) = (ms u).store.get? (w.below [Layout.len]) by
    unfold wordAt
    rw [same]
  apply Classical.byContradiction
  intro changed
  rcases frameWrites _ _ c env _ _ src _ reach step changed with
    ⟨e, mem, h, kind, writing, overlap⟩ | ⟨id, name, root, diff⟩
  · obtain ⟨m', listed⟩ := event_access mem kind
    have eq := (cause reach step listed).1.symm.trans strand
    rw [eq] at listed
    have at_ : MadeAt ms u m' z act h := ⟨listed, prior.actor⟩
    have program : ¬ OwnRelease (ms u) z h := by
      rintro ⟨_, ⟨obj, o, whole, _⟩, _⟩
      have same : h.place.root = w.root := by
        apply Classical.byContradiction
        intro different
        exact Bool.eq_false_iff.mp (ov_overlaps_of_root (y := w.below [Layout.len]) different) overlap
      refine safe ⟨u, m', z, act, h, Nat.le_refl _, .inl (Nat.lt_succ_self _), at_, writing,
        ov_covers_iff.mpr ⟨same.symm, ?_⟩⟩
      rw [whole]
      exact ⟨w.path, rfl⟩
    have actual := (history u m' (.inl less) z act h at_ writing program).2 _ _ _ _ _ _ _ _ V after free vz
    obtain ⟨_, _, event, ev, sid⟩ := turn_of_made at_
    have W := I.redirects.writer run V after bound pre event ev (by rw [sid]; exact vz)
    have launch : LaunchingAt c env (ms j) g := ⟨L.begins.begins.running.1, free, _, _, _, _, L.site⟩
    obtain ⟨b, above, reads⟩ := length
    have apart := listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) L V ne
      (I.unchanged L free (by
        intro copy
        apply passed.1
        have root : w.root = b.place.root := (ov_covers_iff.mp above).1
        rw [(ov_covers_iff.mp covers).1, root]
        exact copy) reads) actual.actual writing
    have off := ov_apart_of_covers apart above (ov_covers_refl h.place)
    rw [Place.overlaps, Bool.or_comm] at overlap
    exact Bool.eq_false_iff.mp off overlap
  · obtain ⟨actor, lookup, _⟩ := prior.actor
    rw [← strand] at lookup
    have under := changed_act reach step lookup diff
    rw [strand] at under
    apply external v l V ne
    rw [(ov_covers_iff.mp covers).1, show w.root = .binding id name from root]
    change v.isPrefixOf id.1 = true
    exact List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans vz under)

/-- Only the cuts actually shared by the three selections need a
launch reading. The companion path is required only for pages and parts. -/
theorem MemberInputs.stableCuts (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (free : ¬ Race (ms j).trace) (external : ∀ v l,
      MemberLaunch c env ms p j st g members cells next v l → k.index ≠ l.index → ¬ OwnRoot v a.place.root)
    {q : Nat} (upto : q ≤ t) {tc : TypeCells T} {val : Valuation}
    {start : Option Sel} {ss : List (StepR T)}
    (paths : ∀ (i : Nat) (step : StepR T) (w : Place), ss[i]? = some step → w.covers a.place = true →
      (ss.take i).foldl (ovStep tc val (ms (j + 1)).store) start = some (.one w) →
      ListedBase view (ms j) g k.index w ∧
        (((∃ ty off, step = .page ty off) ∨ (∃ ty part, step = .part ty part)) →
          ∃ b : Access, b.place.covers (w.below [Layout.len]) = true ∧
            ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k b)) :
    StableCuts ms j q tc val start ss a.place := by
  intro u after earlier touched i step w found covers initial _ _
  have less := Nat.lt_of_lt_of_le earlier upto
  obtain ⟨base, companion⟩ := paths i step w found covers initial
  have safe := I.base_untouched run cut lt made named history L fresh outer from_ passed refers
    free external after less covers base
  exact ⟨safe, fun need => I.length_kept run cut lt made named history L ys fresh outer from_ passed
    refers free external after less touched covers safe (companion need)⟩

end Kernel.CallProof
