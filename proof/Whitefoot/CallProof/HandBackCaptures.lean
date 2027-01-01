module

public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.ConcurrencyProof.StarterPlaces
public import Whitefoot.SafetyProof.LaunchHeader

/-! A launch saves the references its members use from the bindings at
their homes. So each saved value was read, earlier in the execution, from
the home its name still has. -/

@[expose] public section


namespace Kernel.CallProof.HandBackCaptures

open DescribeProof.MemberStacks RowReasons SourceJoins EndOf ReadyArrivalsProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {p t j : Nat}
  {ty : SourceTyping} {f g : Frame SourcePt} {a act : ActId} {r : StrandReach}
  {s u before store : Store} {evs events : List RowEvent} {ctl : Control SourcePt}
  {inside : Option MemberAt} {src : Source}

/-! ## The references a row saves -/

def Unsaved (q : SourcePt) : Prop := q.refs = []

/-- A reference variable that statements of a function of the source use. -/
def Used (src : Source) (x : String) : Prop := ∃ f ∈ src.fns, ∃ ps, x ∈ usedRefs f ps

/-- Every value a point saves is of a reference variable of the source, and
was read through the home of its name in the store at the start of the row. -/
def Kept (src : Source) (r : StrandReach) (s : Store) (inside : Option MemberAt) (act : ActId)
    (q : SourcePt) : Prop :=
  q.refs = [] ∨ q.inside = inside ∧ ∀ x v, (x, v) ∈ q.refs → Used src x ∧
    s.get? ((Place.binding (homeIn inside act x) x).redirectBy r.redirect) = some v

private theorem refs_plain {q : SourcePt} (plain : q.caller = none) : Unsaved q := by
  simp only [Unsaved, SourcePt.refs, plain]

private theorem next_or (w : MemberAt) (q : SourcePt) :
    (w.next q).refs = q.refs ∨ (w.next q).refs = [] := by
  unfold MemberAt.next
  split
  · split
    · rename_i range refs old role
      left
      simp only [SourcePt.refs, role]
    · exact .inr rfl
  · exact .inr rfl

private theorem next_refs {w : MemberAt} {q : SourcePt} (empty : q.refs = []) : (w.next q).refs = [] :=
  (next_or w q).elim (fun same => same.trans empty) id

private theorem next_sub {w : MemberAt} {q : SourcePt} {x : String × Held} (mem : x ∈ (w.next q).refs) :
    x ∈ q.refs := by
  rcases next_or w q with same | none_
  · rwa [same] at mem
  · rw [none_] at mem
    cases mem

private theorem back_refs {q : SourcePt} (empty : q.refs = []) : (backTo inside q).refs = [] := by
  cases inside with
  | none => exact empty
  | some w => exact next_refs empty

private theorem readSaved {names : List String} {seen : List (String × Held)}
    {next : List (String × Held) → SourcePt}
    (row : execRow r (readRefs (homeIn inside act) names seen fun refs => .finish (.goto (next refs))) s evs =
      .ok u events ctl)
    (keep : ∀ refs, ∀ x ∈ (next refs).refs, x ∈ refs) (within : ∀ refs, (next refs).inside = inside)
    (listed : ∀ n ∈ names, Used src n)
    (prior : ∀ x v, (x, v) ∈ seen → Used src x ∧
      s.get? ((Place.binding (homeIn inside act x) x).redirectBy r.redirect) = some v) :
    ∃ q, ctl = .goto q ∧ Kept src r s inside act q := by
  induction names generalizing seen evs with
  | nil =>
    simp only [readRefs, execRow] at row
    cases row
    exact ⟨_, rfl, .inr ⟨within _, fun x v mem => prior x v (keep _ _ mem)⟩⟩
  | cons n names ih =>
    simp only [readRefs, execRow] at row
    split at row
    · rename_i h _ got
      refine ih row (fun n mem => listed n (List.mem_cons_of_mem _ mem)) fun x v mem => ?_
      rcases List.mem_append.mp mem with old | new
      · exact prior x v old
      · cases List.mem_singleton.mp new
        exact ⟨listed _ List.mem_cons_self, got⟩
    · cases row

private theorem headerSaves {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave : SourcePt}
    (row : execRow r (MemberEntry.headerReads lower upper home names next leave) s evs = .ok u events ctl)
    (same : home = homeIn inside act)
    (keep : ∀ lo hi refs, ∀ x ∈ (next lo hi refs).refs, x ∈ refs)
    (within : ∀ lo hi refs, (next lo hi refs).inside = inside) (empty : leave.refs = [])
    (listed : ∀ n ∈ names, Used src n) :
    ∃ q, ctl = .goto q ∧ Kept src r s inside act q := by
  subst home
  rw [MemberEntry.headerReads, execRow] at row
  split at row
  · rw [execRow] at row
    split at row
    · split at row
      · split at row
        · exact readSaved row (keep _ _) (within _ _) listed fun _ _ no => absurd no List.not_mem_nil
        · simp only [execRow] at row
          cases row
          exact ⟨leave, rfl, .inl empty⟩
      · cases row
    · cases row
  · cases row

private theorem edgeUnsaved {prm : RowParams} {info : PosLookup} {fn : SourceFn} {pos : SPos} {ph : Nat}
    {established : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {own : List String} :
    RowEnds (Control.Settled Unsaved) RowFine
      (edge (fun q _ => q) prm info fn act pos ph established target first own) := by
  unfold edge
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact .finish _ (refs_plain rfl)
    | dsimp only
    | split

/-- Outside a launch point only the header of a counted loop saves values. -/
private theorem plainCases {c : SiteCode} (texts : ReaderTexts c.base.params c.base.source) {pt : SourcePt}
    (plain : pt.caller = none)
    (stands : ∀ f pi s, c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
        RowStands c.base.params c.base.source f pt s) (act : ActId) :
    (∃ fn pi, fn ∈ c.base.source.fns ∧ posInfo fn pt.pos = some pi ∧ c.plainRow pt act = loopHeaderRow fn pt act) ∨
      RowEnds (Control.Settled Unsaved) RowFine (c.plainRow pt act) := by
  have source : RowEnds (Control.Settled Unsaved) RowFine
      (sourceRowOf c.base.params c.base.source posInfo pt act) :=
    sourceRowWith_ends (mk := fun q _ => q) texts (fun _ _ none => refs_plain none) posInfo plain
      (stands _ _ _) act
  by_cases header : (pt.phase == 2 && c.isLoop pt.fn pt.pos) = true
  · cases found : c.base.source.fn? pt.fn with
    | none =>
      have eq : c.plainRow pt act = sourceRowOf c.base.params c.base.source posInfo pt act := by
        simp only [SiteCode.plainRow, found]
      rw [eq]
      exact .inr source
    | some fn =>
      have eq : c.plainRow pt act = loopHeaderRow fn pt act := by
        simp only [SiteCode.plainRow, found, header, ↓reduceIte]
      cases info : posInfo fn pt.pos with
      | none =>
        right
        rw [eq, loopHeaderRow, info]
        exact .outside _ (by decide +kernel)
      | some pi => exact .inl ⟨fn, pi, List.mem_of_find?_eq_some found, info, eq⟩
  · right
    unfold SiteCode.plainRow
    split
    · exact source
    · split
      · rename_i yes
        exact (header yes).elim
      · split
        · unfold loopEndRow
          split
          · exact .outside _ (by decide +kernel)
          · refine .read _ _ fun _ => ?_
            split
            · exact .write _ _ _ (.finish _ (refs_plain plain))
            · exact .outside _ (by decide +kernel)
        · split
          · exact edgeUnsaved
          · exact source

private theorem unsavedLeads (h : ctl.Settled Unsaved) : ctl.LeadsTo Unsaved Unsaved Unsaved := by
  cases ctl <;> first
    | exact h
    | exact ⟨h.2, h.1⟩
    | exact h.2
    | exact True.intro
    | exact h.elim

private theorem memberLeads {w : MemberAt} {own : ActId} (h : ctl.Settled Unsaved) :
    (w.control own ctl).LeadsTo Unsaved Unsaved Unsaved := by
  cases ctl <;> first
    | exact next_refs h
    | exact ⟨next_refs h.2, h.1⟩
    | exact next_refs h.2
    | exact ⟨next_refs h.2, fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact next_refs (h.1 x hx)⟩
    | exact h
    | exact True.intro
    | exact h.elim

private theorem weaken (h : ctl.LeadsTo Unsaved Unsaved Unsaved) :
    ctl.LeadsTo (Kept src r s inside act) Unsaved Unsaved :=
  Control.LeadsTo.mono (fun _ => .inl) (fun _ h => h) (fun _ h => h) h

private theorem siteSaves {prm : RowParams} {src : Source} {site : SourceSite} {pt : SourcePt}
    (row : execRow r (siteRow prm src site pt act) s [] = .ok u events ctl) :
    ctl.LeadsTo (Kept src r s pt.inside act) Unsaved Unsaved := by
  unfold siteRow at row
  split at row
  · simp [execRow] at row
  rename_i body fn
  split at row
  · split at row
    · split at row
      · simp [execRow] at row
      rename_i entries made
      split at row
      · simp [execRow] at row
      · simp only [execRow] at row
        cases row
        refine ⟨.inl (back_refs (refs_plain rfl)), fun e he => ?_⟩
        obtain ⟨_, _, at_⟩ := SourceCopies.mapM_ok_mem made e he
        obtain ⟨_, _, ⟨_, _, eq⟩ | eq⟩ := siteMember_entry at_
        · rw [eq]
          exact (rfl : (SourceSite.entry site _ _).refs = [])
        · rw [eq]
          exact next_refs (refs_plain rfl)
    · obtain ⟨q, rfl, kept⟩ := readSaved (src := src) row
        (fun refs x mem => by
          simp only [SourcePt.refs] at mem
          exact (List.mem_filter.mp mem).1)
        (fun _ => rfl) (fun _ mem => ⟨body, List.mem_of_find?_eq_some fn, _, mem⟩)
        (fun _ _ no => absurd no List.not_mem_nil)
      exact kept
  · split at row
    · simp only [execRow] at row
      cases row
      refine ⟨.inl (back_refs (refs_plain rfl)), fun e he => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact next_refs (refs_plain rfl)
    · simp [execRow] at row

/-- A row that goes on at a point with saved values read each of them
from the home that a launch at this point gives its name. The entries
it begins save none. -/
theorem rowSaves (inputs : CalleeRows.Inputs c ty) (good : c.code.Good f.point)
    (row : execRow r (Code.rowAt c f.point f.act) before [] = .ok store events ctl) :
    ctl.LeadsTo (Kept c.code.base.source r before f.point.inside f.act) Unsaved Unsaved := by
  cases site : c.code.siteAt f.point with
  | some z =>
    change execRow r (c.code.rowAt f.point f.act) before [] = _ at row
    simp only [SiteCode.rowAt, site] at row
    exact siteSaves row
  | none =>
    cases role : f.point.caller with
    | none =>
      have at_ : (Code.rowAt c f.point f.act : Row SourcePt) = c.code.plainRow f.point f.act := by
        show c.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site, role]
      have outside : f.point.inside = none := by simp only [SourcePt.inside, role]
      rw [at_] at row
      rw [outside]
      rcases plainCases inputs.texts role (fun _ _ _ fn info rows =>
          rows_stand inputs.accepts inputs.texts inputs.once (good_steady good role) fn info rows) f.act with
        ⟨fn, pi, own, info, eq⟩ | ends
      · rw [eq, MemberEntry.ordinaryHeader fn f.point f.act pi info] at row
        obtain ⟨q, rfl, kept⟩ := headerSaves (src := c.code.base.source) (inside := none) (act := f.act) row rfl
          (fun _ _ refs x mem => by
            simp only [SourcePt.refs] at mem
            exact (List.mem_filter.mp mem).1)
          (fun _ _ _ => rfl) (refs_plain role) (fun _ mem => ⟨fn, own, _, mem⟩)
        exact kept
      · exact weaken (unsavedLeads (ends.exec row))
    | some caller =>
      cases caller with
      | call b =>
        rcases DescribeProof.MemberStacks.call_row inputs.accepts inputs.texts inputs.once good role row with
          rfl | ⟨entry, args, g, rfl, plain, _⟩
        · exact True.intro
        · exact ⟨.inl rfl, refs_plain plain⟩
      | member w =>
        have placed := good.placed
        unfold SiteCode.Placed at placed
        simp only [role] at placed
        have within : f.point.inside = some w := by simp only [SourcePt.inside, role]
        rw [within]
        by_cases on : f.point.phase = memberReturnPhase
        · have at_ : (Code.rowAt c f.point f.act : Row SourcePt) = w.handBack f.act := by
            show c.code.rowAt f.point f.act = _
            simp only [SiteCode.rowAt, site, role, placed, on, beq_self_eq_true, ↓reduceIte]
          rw [at_] at row
          have ret := own_execRow_finishes r
            (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) row
          subst ctl
          exact True.intro
        · have at_ : (Code.rowAt c f.point f.act : Row SourcePt) =
              w.row f.act (c.code.marking.plainRow { f.point with caller := none } f.act) := by
            show c.code.rowAt f.point f.act = _
            have on : (f.point.phase == memberReturnPhase) = false := by simpa using on
            simp only [SiteCode.rowAt, site, role, placed, on, Bool.false_eq_true, ↓reduceIte]
          rw [at_] at row
          rcases plainCases (c := c.code.marking) (pt := { f.point with caller := none })
              (marking_texts inputs.texts) rfl (fun fn pi s found info rows => marking_stands
                (good_stands (pt := f.point) inputs.accepts inputs.texts inputs.once good
                  (.inr ⟨⟨w, role⟩, on⟩) fn pi s found info rows)) f.act with ⟨fn, pi, own, info, eq⟩ | ends
          · rw [eq, MemberEntry.ordinaryHeader fn _ f.act pi info, MemberEntry.nestedHeader] at row
            obtain ⟨q, rfl, kept⟩ := headerSaves (src := c.code.base.source) (inside := some w) (act := f.act) row rfl
              (fun _ _ refs x mem => by
                have mem := next_sub mem
                simp only [SourcePt.refs] at mem
                exact (List.mem_filter.mp mem).1)
              (fun _ _ _ => next_inside w _) (next_refs (refs_plain rfl))
              (fun _ mem => ⟨fn, own, _, mem⟩)
            exact kept
          · obtain ⟨src, eq, from_⟩ := (w.row_ends f.act (K := Control.Settled Unsaved) (out := RowFine)
              (K' := fun ctl => ∃ src, ctl = w.control f.act src ∧ src.Settled Unsaved)
              (fun src h => ⟨src, rfl, h⟩) (by decide +kernel) ends).exec row
            subst eq
            exact weaken (memberLeads from_)
      | launch _ _ _ =>
        unfold SiteCode.Good at good
        simp only [role] at good
        rw [site] at good
        exact absurd good.1 (by simp)

#print axioms rowSaves

/-! ## The turn at which a saved value was read -/

/-- Each value saved at a point is of a reference variable of the source. It
was read at an earlier turn, while this activation ran, at the home its name
still has. -/
def Captured (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat)
    (a : ActId) (q : SourcePt) : Prop :=
  ∀ x v, (x, v) ∈ q.refs → Used c.code.base.source x ∧ ∃ n < t, ∃ s st g, RunningFrame c env (ms n) s st g ∧ g.act = a ∧
    (ms n).store.get? ((Place.binding (homeIn q.inside a x) x).redirectBy st.redirect) = some v

private theorem noneCaptured {q : SourcePt} (empty : Unsaved q) : Captured c env ms t a q := by
  intro x v mem
  unfold Unsaved at empty
  rw [empty] at mem
  cases mem

theorem captured (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms t)
    {s st} (active : RunningFrame c env (ms t) s st g) : Captured c env ms t g.act g.point := by
  have on : ∀ j, j ≤ t → StandingFrames.On (Captured c env ms t) (ms j) := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      rw [run.1] at hy
      obtain rfl := List.mem_singleton.mp hy
      refine StandingFrames.at_run rfl fun h mem => ?_
      obtain rfl := List.mem_singleton.mp mem
      exact noneCaptured (refs_plain c.code.entry_caller)
    | succ j ih =>
      intro early
      have reach := run.started (Nat.le_of_succ_le early)
      obtain ⟨src, step⟩ := run.2 j early
      have live : (ms (j+1)).ended = none := by
        cases h : (ms (j+1)).ended with
        | none => rfl
        | some v =>
          have same := reaches_from_ended (run.reaches early (Nat.le_refl t)) (by simp [h])
          have no := active.2.1
          rw [same, h] at no
          cases no
      refine (StandingFrames.stepAtFrame (K' := Captured c env ms t) reach step
        (ih (Nat.le_of_succ_le early)) (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => h) ?_).resolve_left
          (fun bad => bad live)
      intro f head _ _ id isStrand y lookup u evs ctl exec
      subst src
      have eq := StepWalk.found_id lookup
      subst id
      have running : RunningFrame c env (ms j) y.id y f := by
        obtain ⟨_, _, raw⟩ := stepBy_next step
        refine ⟨reach, (stepStrand_next_shape raw).1, lookup, ?_⟩
        simp only [rowFrame?, lookup, Option.bind_some] at head
        cases hp : y.pending <;> cases hm : y.mode <;> simp [hp, hm] at head
        refine ⟨rfl, rfl, ?_⟩
        cases hs : y.frames with
        | nil => simp [hs] at head
        | cons f fs =>
          simp [hs] at head
          exact ⟨fs, by rw [head]⟩
      have row := rowSaves inputs
        (HandBackHomes.running inputs (run.before (Nat.le_of_succ_le early)) running).1 exec
      have carry : ∀ q, Kept c.code.base.source y.reach (ms j).store f.point.inside f.act q →
          Captured c env ms t f.act q := by
        intro q kept
        rcases kept with empty | ⟨same, reads⟩
        · exact noneCaptured empty
        · intro x v mem
          obtain ⟨used, read⟩ := reads x v mem
          refine ⟨used, j, early, _, _, _, running, rfl, ?_⟩
          rw [same, ← Lineage.reachRedirect y]
          exact read
      cases ctl <;> first
        | exact carry _ row
        | exact ⟨carry _ row.1, fun _ _ => noneCaptured row.2⟩
        | exact fun _ _ => noneCaptured row
        | exact ⟨carry _ row.1, fun _ e at_ _ _ => noneCaptured (row.2 e (List.mem_of_getElem? at_))⟩
        | exact True.intro
  obtain ⟨_, _, look, _, mode, fs, frames⟩ := active
  apply on t (Nat.le_refl _) st (List.mem_of_find?_eq_some look) g
  rw [Strand.facing, mode, frames]
  exact List.mem_cons_self

#print axioms captured

end Kernel.CallProof.HandBackCaptures
