module

public import Whitefoot.DescribeProof.Returns.ObservationAddress
public import Whitefoot.DescribeProof.Returns.ObservationEnd
public import Whitefoot.DescribeProof.Returns.ObservationTrace

/-!
# An auxiliary observation through a completed earlier call

Use the activation's own fixed selections. The history identifies the
entry machine, while the original valuation determines which writes
to compare with that call's physical endpoint.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof ClauseReads StateProof

/-- Evidence at the common entry of the two parameters. The address
is derived once the frame supplies the saved binding's root type. -/
structure SupportSite {T : Type} (tc : TypeCells T) (s : Store) (act : ActId)
    (body : Body T) (base c : Place) (j : Nat) where
  x : String
  t : T
  saved : ∃ ks, s.root? (.binding act (entryName x)) = some (.ref base ks)
  param : (x, t, .ref) ∈ body.params
  written : ∃ e ∈ body.row, e.path.param = x ∧ e.cat = .writes
  below : base.covers c = true
  address : ∀ rt, RowEdit.addressTy tc s rt base = some t → FitsBelow tc s rt base →
    ∃ b u, RowEdit.addressTy tc s rt c = some b ∧ tc.elem b = some u
  selected : ∃ e ∈ body.row, ∃ i, UnderEntry s act e (c.below [i]) ∧
    ∃ f ∈ body.row, e.path.param ≠ f.path.param ∧ ∃ q, UnderEntry s act f q ∧ q.overlaps (c.below [j]) = true
  slot : j ≠ Layout.slots
  len : j ≠ Layout.len

theorem support_address {R : Reader} {src : SourceProgram} {base : Place} {s : Store}
    {e : RowEntry} {t : R.BodyTy} {part : ObservedPart} {value : Option Owned}
    {pre : Path} {i : Nat}
    (typed : ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧ (e.path.place (Ty := R.BodyTy)).steps <+: ts)
    (support : MeasureSupportAt (R.setting src) part [] value e.path.steps)
    (path : e.path.steps.map RowStep.part = pre ++ [i])
    (shapes : ∀ q : Path, q <+: pre → shapeAt value q = (ownedAt s (base.below q)).map Owned.shape)
    (rt : Root → Option R.BodyTy) (addr : RowEdit.addressTy (R.cells src) s rt base = some t)
    (fit : FitsBelow (R.cells src) s rt base) :
    ∃ b u, RowEdit.addressTy (R.cells src) s rt (base.below pre) = some b ∧ (R.cells src).elem b = some u := by
  obtain ⟨_, route, tail, rfl⟩ := typed
  have atBase : RowEdit.addressTy (R.cells src) s rt (base.below []) = some t := by
    simpa [Place.below] using addr
  obtain ⟨p, k, _, _, b, u, eq, _, _, _, _, atWindow, elem⟩ :=
    support.window (suffix := tail) route (Writes.bind_at_nil _) fit atBase (by
      intro q before ne
      simp only [List.nil_append, path] at before ne
      exact shapes q (List.prefix_of_prefix_length_le before (List.prefix_append _ _) (by
        have lt := Nat.lt_of_le_of_ne before.length_le (fun eq => ne (before.eq_of_length eq))
        simp only [List.length_append, List.length_singleton] at lt
        omega)))
  simp only [List.nil_append, path] at eq
  obtain rfl := List.append_inj_left' eq rfl
  exact ⟨b, u, atWindow, elem⟩

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior ms : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy}
  {a a1 a2 : ArrivalAt (R.setting src)} {p q : SPt} {args : SValuation → Prop}

open StateProof.CallWrites

/-- A row restriction independent of the type of the window. -/
def ParentSafe {T : Type} (s : Store) (act : ActId) (body : Body T) (c : Place) : Prop :=
  ∀ e ∈ body.row, e.cat = .writes → ∀ y, UnderEntry s act e y → y.covers c = false

theorem SupportSite.safe {T : Type} {tc : TypeCells T} {store : Store}
    {b : Body T} {base c : Place} {j : Nat} (site : SupportSite tc store act b base c j)
    (apart : ParameterWritesApart store b act) : ParentSafe store act b c := by
  intro f hf cat y under
  obtain ⟨e, he, i, measured, other, ho, ne, q, foreign, hit⟩ := site.selected
  exact parent_spared apart he measured ho ne foreign hit hf cat under

/-- Every listed write is either away from the original capture or
under an entry which misses the parent of the two selections. -/
theorem ParentSafe.spares {base c : Place}
    (safe : ParentSafe a1.entry act body c) (below : base.covers c = true)
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (laws : StateLaws (R.setting src)) (formed : info.formedIn st = true)
    (S : RowStart (knownOf R src g) body act st a1) (rows : RowsSelected (R.setting src) st body.row)
    (cover : CoversUnder (R.setting src) st a1 v)
    (before : AtFormals st v (Observations body.row a1))
    (returned : CallReturned (R.setting src) st info v a1 a2 params result)
    {r : String} {d : FormalReads} {ks : List Place}
    (formal : st.formal? r = some d) (cap : a1.capture d = some (.ref base ks)) :
    ∀ y, StateProof.CallWrites.WrittenAt st info v a1.store y → y.covers c = false := by
  rintro y ⟨w, listed, t, ps, chosen, places, mem⟩
  rcases listed_origin laws S.wf.wellFormed formed cover returned before S.separate
      (fun r d hd => S.saved r d (S.formal hd)) (S.rows laws rows cover (call_rooted formed)).2 formal cap
      (slot := base) List.mem_cons_self listed chosen places mem with off | ⟨f, hf, cat, under, _⟩
  · exact (Bool.or_eq_false_iff.mp (ov_apart_of_covers off (ov_covers_refl y) below)).1
  exact safe f hf cat y under

theorem support_passage (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (within : ms <:+ m :: prior) (ended : R.CallEnded src s act ms p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (given : args v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    (returned : CallReturned (R.setting src) (st.applyAll pre) info v a1 a2 params result)
    {base c : Place} {j : Nat}
    (site : SupportSite (R.cells src) a.entry act body base c j)
    (initial : RowStart (knownOf R src g) body act st a)
    {inputs : SValuation → Prop} (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    (before : AtFormals (st.applyAll pre) v (Observations body.row a1))
    {r : String} {d : FormalReads} {ks : List Place}
    (formal : (st.applyAll pre).formal? r = some d) (cap : a1.capture d = some (.ref base ks))
    (kept : ownedAt a1.store (c.below [j]) = ownedAt a.store (c.below [j])) :
    ownedAt a1.store (c.below [j]) = ownedAt a2.store (c.below [j]) := by
  obtain ⟨listed, valid, formed⟩ := call_transfer h.accepts h.reads into state
  have first : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact listed
  have S := initial.acts h.laws valid (known_along h hg first name).2 taken ⟨v, given⟩
  have site' : SupportSite (R.cells src) a1.entry act body base c j := by
    rw [(unplaced_kept taken ⟨v, given⟩).2.1]
    exact site
  have off := (site'.safe S.apart).spares site'.below h.laws formed S (row.selected h hg first name)
    cover before returned formal cap
  have outside : ∀ y, StateProof.CallWrites.WrittenAt (st.applyAll pre) info v a1.store y →
      y.covers (c.below [j]) = true → (c.below [j]).covers y = true := by
    intro y write over
    rcases RowHeldFit.covers_snoc over with hit | rfl
    · exact (Bool.false_ne_true ((off y write).symm.trans hit)).elim
    exact ov_covers_refl _
  have apart := initial.apart
  obtain ⟨now, prev, made, earlier, f, strand, store, events, ctl, atEnd, actual,
    sub, call, rfl, rfl, ends, passed, leaves, _⟩ := ended
  have history := sub.trans within
  have tail : prev <:+ prior := List.suffix_of_suffix_length_le
    ((List.suffix_cons _ _).trans history) (List.suffix_cons _ _) (by
      have := history.length_le
      simpa only [List.length_cons, Nat.succ_le_succ_iff] using this)
  have change := (StateProof.CallWrites.returned_of (u := v) rfl rfl rfl returned).changed
  by_cases constant : ∃ y, base.root = .constant y
  · obtain ⟨y, constant⟩ := constant
    have root : (c.below [j]).root = .constant y := (ov_covers_iff.mp site.below).1.trans constant
    exact support_constant root (execution_suffix _ now prev so.execution history) call ends leaves into state given
      cover (Bool.and_eq_true_iff.mp formed).1 (passed pre info post st into state v given cover) change outside kept
  have fixed : ∀ y, base.root ≠ .constant y := fun y eq => constant ⟨y, eq⟩
  have lands := h.lands free so.execution
  obtain ⟨ks, root⟩ := site.saved
  obtain ⟨W, first, before, begins, saved, rfl, rfl, origin, _, _⟩ :=
    origin_at_call lands covered so history call root
  have atCall := call.before.trans tail
  have same := origin.body_eq h covered free so atCall begins call.ready call.own hg name row
  subst body
  have runs := lands.earlier so.execution (begins.sub.trans atCall)
  rw [saved] at site apart
  obtain ⟨ks, held⟩ := site.saved
  obtain ⟨e, mem, param, write⟩ := site.written
  have binding := origin.written_address runs.source runs.owned.2.agree (CountRows.cells_lawful runs.source)
    site.param mem param write held fixed
  obtain ⟨b, u, addr, elem⟩ := site.address _ binding.1 binding.2
  obtain ⟨read, hr, i, measured, other, ho, ne, y, foreign, hit⟩ := site.selected
  have old : W.Old c.root := by rw [(ov_covers_iff.mp site.below).1]; exact origin.old
  have window := SupportWindow.of_entries origin.chosen apart hr measured ho ne foreign hit old elem site.slot site.len
  exact support_end (lands.suffix so.execution history) (execution_suffix _ now prev so.execution history)
    (fun k l seg => direct_before lands covered so k l (seg.trans tail))
    (so.calls made ((atCall.trans (List.suffix_cons _ _)).subset List.mem_cons_self))
    origin window (fun y => by rw [(ov_covers_iff.mp site.below).1]; exact fixed y) addr call ends leaves into state given cover
    (Bool.and_eq_true_iff.mp formed).1 (passed pre info post st into state v given cover) change outside kept

end Kernel.ReferentVersions
