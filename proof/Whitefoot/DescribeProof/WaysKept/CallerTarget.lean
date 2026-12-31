module

public import Whitefoot.DescribeProof.WaysKept.SelectedLength
public import Whitefoot.DescribeProof.WaysKept.WindowLayout
public import Whitefoot.DescribeProof.WaysKept.Occupancy
public import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Layout changes visible to the caller [REF-2, WIN-1]

For a lookup that differs, locate an actual reference argument whose
declared writes overlap the changed word. Only such a change needs a
comparison with the execution of the callee.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend

variable {σ : StateSetting} {st : State σ} {v : SValuation} {info : CallInfo σ}
  {a a' : ArrivalAt σ} {params sent : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- A change at a descendant of an owned value comes from a write
through a parameter. This includes writing the enclosing value. -/
theorem changed_argument (wf : WF st) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a a' params result) (args : ReturnArgs σ st info v sent)
    {p : Place} {c d : Owned} (left : ownedAt a.store p = some c) (right : ownedAt a'.store p = some d)
    {path : Path} (changed : c.at? path ≠ d.at? path) :
    ∃ e ∈ sent, ∃ row, (e.name, row) ∈ σ.rowWrites info.callee ∧
      ∃ q ∈ heldPlaces e.held, q.overlaps (p.below path) = true := by
  by_cases hit : ∃ x ∈ callPlaces σ st info v a.store, x.2.overlaps (p.below path) = true
  · obtain ⟨⟨name, w⟩, hw, overlap⟩ := hit
    change w.overlaps (p.below path) = true at overlap
    obtain ⟨e, he, row, writes, q, hq, over⟩ := written_argument wf formed args hw
    refine ⟨e, he, row, writes, q, hq, ?_⟩
    cases eq : q.overlaps (p.below path) with
    | true => rfl
    | false => exact (ov_apart_of_covers eq over (ov_covers_refl _)).symm.trans overlap
  have same := held_unwritten (p := p.below path) returned fun x hx =>
    Bool.eq_false_iff.mpr fun eq => hit ⟨x, hx, eq⟩
  have equal : ownedAt a.store (p.below path) = ownedAt a'.store (p.below path) := by
    unfold ownedAt
    rw [same]
  unfold Place.below at equal
  rw [StateProof.ownedAt_suffix, StateProof.ownedAt_suffix, left, right, Option.bind_some, Option.bind_some] at equal
  exact absurd equal changed

/-- The information for a changed layout word along the particular walk.
A change must be to the length, and a decrease past the selected offset
must have consumed the physical slot. -/
def LayoutChanges {T : Type} (tc : TypeCells T) (placeTy : σ.Ty → Option T) (st : State σ) (v : SValuation) (tg : RefTarget) (s t : Store) (held : Held)
    (passed : List (String × Held)) (callee : String) (history : History) (i : Nat) (root : Root) (p : Place) (ty : σ.Ty) (path : SPath) (r : Path) (a b : Owned) : Prop :=
  WalkOrigin st v tg p ty path → ownedAt s p = some a → ownedAt t p = some b → LiesAlong held (p.below r) →
  ∀ tp, walkPath σ (contentIndex (evalAll σ v st)) a ty path = some (r, tp) →
  ∀ u el c d z k, TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
    (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
    ∀ word ∈ layoutPaths σ el c (.slot z), c.at? word ≠ d.at? word →
      (∃ name arg, (name, arg) ∈ passed ∧ (∃ row, (name, row) ∈ σ.rowWrites callee) ∧
        ∃ q ∈ heldPlaces arg, q.overlaps ((p.below u).below word) = true) →
      WindowEdit (σ := σ) tc placeTy history i root held (p.below u) el c d

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- Recover the binding from the caller's trace even for a reference the
analysis has stopped tracking. The range base suffices for an empty run. -/
theorem body_target (h : DescribePremises w permits src env start received)
    (know : FormalsApart.RunsKnown R src) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s act earlier k rs atEnd)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (leaves : R.CallLeaves src atEnd atEnd (SPt.of g.point) q a1 args a2)
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier s g) a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    (heads : HeadsKept a1.store a2.store held) {tg : RefTarget} {ty : (R.setting src).Ty}
    {placeTy : (R.setting src).Ty → Option R.BodyTy} (layout : WindowSteps (R.setting src) (R.cells src) placeTy)
    (changes : ∀ i, lastBind atEnd.trace (.binding act root) = some (i, heldPlaces held, held.support) →
      ∀ p el path r a b, LayoutChanges (R.cells src) placeTy (st.applyAll before) v tg a1.store a2.store held passed info.callee atEnd.trace i
        (.binding act root) p el path r a b)
    (tables : tg.entriesLength = true → TablesKept a1.store a2.store held)
    (selected : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  refine heads.target_with_tables h.laws (body_present h know free ex direct row ends leaves actual into state taken admits covers
    returned mem place holds valid1 valid2) ?_ tables selected
  intro p a b el tp path r origin _ _ here there along walk
  have refers : held.targets = some (heldPlaces held) := by
    rcases along with ⟨z, hz, _⟩ | ⟨base, es, ks, rfl, _⟩
    · exact held_targets (h := held) (List.mem_append_left _ hz)
    · rfl
  obtain ⟨_, formed, well, _⟩ := call_continues know h.accepts into state
  have atRoot : made.store.root? (.binding act root) = some held :=
    (binding_before h.laws taken (wellFormed_iff.mp (know.states _ _ state)) formed
      (call_operands h.reads into) ⟨v, admits, covers⟩ mem place holds refers valid1).1
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  obtain ⟨i, _, recorded, _⟩ := ExitHistory.recordedAt ((h.runsAt free reach).owned).1 _ _ _ atRoot refers
  have bound := ((quiet_through_return h free ex (List.suffix_cons m prior) row ends).1 root).trans recorded
  have still : refValid atEnd.trace (.binding act root) = true := by
    rw [← (h.validity atEnd.trace _).1, ← leaves.1]
    exact valid2
  refine slots_of_history h.laws still bound heads here there along ?_
  intro u t c d z k leads left right element slot pre
  have change := changes i bound p el path r a b origin here there along tp walk u t c d z k
    leads left right element slot pre
  have left' : ownedAt a1.store (p.below u) = some c := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, here, Option.bind_some, left]
  have right' : ownedAt a2.store (p.below u) = some d := by
    unfold Place.below
    rw [StateProof.ownedAt_suffix, there, Option.bind_some, right]
  obtain ⟨sent, given, passedAt⟩ := actual.2 _ _ _ _ into state v admits covers
  have below := RowLastBinding.below_below p u ((R.setting src).toRelSetting.slotPath t k)
  have above : ((p.below u).below ((R.setting src).toRelSetting.slotPath t k)).covers (p.below r) = true := by
    rw [below]
    exact ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
  have changed := fun (word : Path) (hw : word ∈ layoutPaths (R.setting src) t c (.slot z))
      (diff : c.at? word ≠ d.at? word) =>
    WindowEdit.keeps h.laws layout still bound heads along left' right' element slot above hw diff
      (change word hw diff (by
          obtain ⟨e, he, row', writes, q', hq, over⟩ := changed_argument (wellFormed_iff.mp well)
            (ClauseReads.continuation_formed know.formed into state) returned given left' right' diff
          exact ⟨e.name, e.held, passedAt e he, ⟨row', writes⟩, q', hq, over⟩))
  constructor
  · intro word hw
    refine Classical.byContradiction fun diff => ?_
    have len := (changed word (List.mem_append_right _ hw) diff).1
    have apart := h.laws.support_beside_len t c z word len word hw
    have self : word.isPrefixOf word = true := List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil _⟩
    simp [pathsApart, self] at apart
  · by_cases same : ∀ word, (R.setting src).measurePath t c "len" = some word → c.at? word = d.at? word
    · exact .inl same
    refine Classical.byContradiction fun no => same fun word len => Classical.byContradiction fun diff => ?_
    rw [← below] at no
    exact no (changed word (List.mem_append_left _ (Option.mem_toList.mpr len)) diff).2

end Kernel.WaysKept
