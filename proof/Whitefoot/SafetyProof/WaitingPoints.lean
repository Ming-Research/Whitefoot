module

public import Whitefoot.CalleeRoles
public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.ConcurrencyProof.StepHistory
public import Whitefoot.SafetyProof.WaitingOutside

/-!
# Where a strand that waits goes on

A strand that waits for the host, for contexts it joins or for an atomic
statement to take effect began to wait with a row of the frame on its stack, and
goes on where that row's control says (`waitedAfter`, `waited`). A row of a
function's own statement goes on in the same function's own code, and a member's in
the same member (`row_near`), so a waiting strand does too (`waiting_near`).
-/

@[expose] public section


namespace Kernel.WaitingPoints

section Machine

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}

/-- The controls after which a strand can wait. -/
def waits : Control P → Bool
  | .join _ | .joinOne _ _ | .overlap _ _ _ | .atomicBegin _ _ _ | .host _ _ _ _ _ _ => true
  | _ => false

/-- A record that waits after a step of its strand ran the row that made it
wait, whose frame it has, there or where it goes on, or waited before. -/
theorem waitedAfter {x X : Strand P} {next : P} (step : stepBy c env m s = some n) (hs : m.strand? s = some x)
    (hX : n.strand? s = some X) (on : X.mode.onward = some next) :
    (∃ f callers store evs ctl, StepUses.Ran c m x f callers store evs ctl ∧ waits ctl = true ∧
      next ∈ ctl.continuations ∧ ∃ g, X.frames = g :: callers ∧ (g.point = f.point ∨ g.point = next)) ∨
    (x.mode.onward = some next ∧ X.frames = x.frames) := by
  obtain ⟨v, es, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw] at hX
  replace hX : v.strand? s = some X := hX
  obtain ⟨hend, ⟨y, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = y := Option.some.inj (hs.symm.trans look)
  have hid : x.id = s := StepWalk.found_id look
  have pick : ∀ {L : List (Strand P)} {Y : Strand P}, v.strands = Strands.setL L Y → Y.id = s → X = Y := by
    intro L Y eq id
    have found : (({ v with strands := L } : Machine P).setStrand Y).strand? s = some X := by
      show Strands.strandAt (Strands.setL L Y) s = some X
      rw [← eq]
      exact hX
    exact ChildEvents.strand?_setStrand id found
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, eq⟩ | ⟨_, _, eq⟩
    · obtain rfl := pick eq hid
      exact .inr ⟨on, rfl⟩
    · obtain rfl := pick eq hid
      exact .inr ⟨on, rfl⟩
  | nil =>
    cases hm : x.mode with
    | joining ids cells next' =>
      have eq := pick (ReplaySteps.joining_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid)
      rw [eq, HeldLive.goto_mode] at on
      cases on
    | host k dest writes next' made =>
      have eq := pick (ReplaySteps.resume_strands hend look active room hp hm raw)
        ((StepWalk.goto_id _ _).trans hid)
      rw [eq, HeldLive.goto_mode] at on
      cases on
    | atomic o' h' old next' =>
      simp only [stepStrand, hend, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
      simp only [atomicStep] at raw
      split at raw
      · split at raw
        · cases raw
          obtain rfl := ChildEvents.strand?_setStrand (by exact hid) hX
          exact .inr ⟨on, rfl⟩
        · cases raw
      · split at raw
        · cases raw
        · split at raw
          · cases raw
          · cases raw
            have eq := ChildEvents.strand?_setStrand (by exact (StepWalk.goto_id _ _).trans hid) hX
            rw [eq, HeldLive.goto_mode] at on
            cases on
          · split at raw
            · cases raw
              obtain rfl := ChildEvents.strand?_setStrand (by exact hid) hX
              exact .inr ⟨on, rfl⟩
            · cases raw
    | run =>
      have idle : ∀ {md : Mode P}, md = x.mode → md.onward = some next → False := by
        intro md is there
        rw [is, hm] at there
        cases there
      have put : ∀ {M : Machine P} {Y : Strand P}, (M.setStrand Y).strand? s = some X → Y.id = s →
          Y.mode = x.mode → False := fun found id same =>
        idle same ((ChildEvents.strand?_setStrand id found) ▸ on)
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      rename_i f callers frames
      split at raw
      · cases raw
      rename_i store evs ctl row
      have ran : StepUses.Ran c m x f callers store evs ctl := ⟨hp, hm, frames, row⟩
      obtain ⟨M, accs, eff, windows, strands, raw⟩ : ∃ (M : Machine P) (accs : List Access) (eff : List Effect)
          (windows : List (ActId × List WindowExtent)), M.strands = m.strands ∧
          applyControl env M { x with steps := x.steps + 1, windows := windows } f callers ctl accs eff =
            .next v es :=
        ⟨_, _, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands], raw⟩
      have stay : ∀ {L : List (Strand P)}, L = M.strands → Strands.strandAt L s = some X → False := by
        intro L eq found
        rw [eq, strands] at found
        obtain rfl : x = X := Option.some.inj (look.symm.trans found)
        exact idle rfl on
      have began : ∀ {M : Machine P} {Y : Strand P} {next' : P} {g : Frame P}, (M.setStrand Y).strand? s = some X →
          Y.id = s → Y.mode.onward = some next' → Y.frames = g :: callers → waits ctl = true →
          next' ∈ ctl.continuations → (g.point = f.point ∨ g.point = next') →
          ∃ f callers store evs ctl, StepUses.Ran c m x f callers store evs ctl ∧ waits ctl = true ∧
            next ∈ ctl.continuations ∧ ∃ g, X.frames = g :: callers ∧ (g.point = f.point ∨ g.point = next) := by
        intro M Y next' g found id there stack wait goes at_
        obtain rfl := ChildEvents.strand?_setStrand id found
        obtain rfl : next' = next := Option.some.inj (there.symm.trans on)
        exact ⟨f, callers, store, evs, ctl, ran, wait, goes, g, stack, at_⟩
      cases ctl <;> simp only [applyControl] at raw <;> (repeat' split at raw) <;> first
        | contradiction
        | (cases raw; exact (put hX hid rfl).elim)
        | (cases raw; exact .inl (began hX hid rfl rfl rfl List.mem_cons_self (.inl rfl)))
        | (cases raw; exact .inl (began hX hid rfl rfl rfl List.mem_cons_self (.inr rfl)))
        | (cases raw; exact .inl (began hX hid rfl frames rfl List.mem_cons_self (.inl rfl)))
        | (cases raw; exact (stay (by rw [Machine.emit_strands]) hX).elim)
        | (cases raw; exact (stay (by rw [Strands.setCounts_strands, Machine.emit_strands]) hX).elim)

/-- The point a waiting strand goes on at is `near` that of its frame, where each
row that makes a strand wait goes on near its own. -/
theorem waited {near : P → P → Prop} (stands : ∀ p n, near p n → near n n)
    (rows : ∀ u, Reaches c env (Machine.start c) u → ∀ x ∈ u.strands, ∀ f callers store evs ctl,
      StepUses.Ran c u x f callers store evs ctl → waits ctl = true → ∀ n ∈ ctl.continuations, near f.point n)
    (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, ∀ g fs next, st.frames = g :: fs → st.mode.onward = some next → near g.point next := by
  refine reaches_invariant (fun m : Machine P => ∀ st ∈ m.strands, ∀ g fs next, st.frames = g :: fs →
    st.mode.onward = some next → near g.point next) ?_ ?_ reach
  · intro st mem g fs next _ on
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
    subst mem
    cases on
  · intro a b src before ih step st mem g fs next frames on
    rcases HeldLive.stepRecords step with ⟨x, Y, look, _, found, _, all⟩ | same
    · rcases all st mem with was | is | born
      · exact ih st was g fs next frames on
      · rw [is] at frames on
        cases src with
        | strand s =>
          have old := List.mem_of_find?_eq_some look
          have step' : stepBy c env a s = some b := step
          rcases waitedAfter step' look found on with
            ⟨f, callers, store, evs, ctl, ran, wait, goes, k, stack, at_⟩ | ⟨there, kept⟩
          · have near_ := rows a before x old f callers store evs ctl ran wait next goes
            obtain ⟨rfl, _⟩ := List.cons.inj (stack.symm.trans frames)
            rcases at_ with eq | eq
            · rw [eq]
              exact near_
            · rw [eq]
              exact stands _ _ near_
          · exact ih x old g fs next (kept.symm.trans frames) there
        | host s =>
          simp only [stepAt] at step
          split at step <;> try contradiction
          unfold produceStep at step
          split at step <;> try contradiction
          rename_i y here
          split at step <;> try contradiction
          rename_i k dest writes goes mode
          split at step <;> try contradiction
          dsimp only at step
          split at step <;> try contradiction
          cases step
          rw [show ∀ (u : Machine P) (es : List Effect) (t : StrandId), (commit u es).strand? t = u.strand? t from
            fun _ _ _ => rfl] at found
          have id : y.id = s := StepWalk.found_id here
          have eq := ChildEvents.strand?_setStrand (by exact id) found
          rw [eq] at frames on
          refine ih y (List.mem_of_find?_eq_some here) g fs next frames ?_
          rw [mode]
          exact on
        | terminate =>
          have back := HeldLive.terminateStrands step
          rw [is, back] at mem
          exact ih Y mem g fs next frames on
      · rw [born.mode] at on
        cases on
    · rw [same] at mem
      exact ih st mem g fs next frames on

end Machine

/-! ## The points of a source's code -/

open SourceJoins OwedRows

/-- `n` is in the code `p` is in: a function's own, or the same member's, where a
member's point is one its statements go on at. -/
structure Near (p n : SourcePt) : Prop where
  plain : p.caller = none → n.caller = none
  inner : ∀ w, p.caller = some (.member w) → n.caller = some (.member w)
  within : ∀ w, n.caller = some (.member w) → ∃ x : SourcePt, x.caller = none ∧ n = w.next x

/-- A member's statement goes on in the member. -/
theorem next_caller (w : MemberAt) {q : SourcePt} (plain : q.caller = none) :
    (w.next q).caller = some (.member w) := by
  unfold MemberAt.next
  rw [plain]
  split <;> rfl

private theorem near_next {p : SourcePt} {w : MemberAt} (role : p.caller = some (.member w)) {q : SourcePt}
    (plain : q.caller = none) : Near p (w.next q) where
  plain none_ := by
    rw [role] at none_
    cases none_
  inner v is := by
    rw [role] at is
    cases is
    exact next_caller w plain
  within v is := by
    rw [next_caller w plain] at is
    cases is
    exact ⟨q, plain, rfl⟩

private theorem near_back (p : SourcePt) {q : SourcePt} (plain : q.caller = none) :
    Near p (backTo p.inside q) := by
  cases role : p.caller with
  | none =>
    have inside : p.inside = none := by simp only [SourcePt.inside, role]
    rw [inside]
    exact ⟨fun _ => plain, fun _ is => (by rw [role] at is; cases is), fun _ is => (by
      change q.caller = _ at is
      rw [plain] at is
      cases is)⟩
  | some r =>
    cases r with
    | member w =>
      have inside : p.inside = some w := by simp only [SourcePt.inside, role]
      rw [inside]
      exact near_next role plain
    | _ =>
      refine ⟨fun is => (by rw [role] at is; cases is), fun _ is => (by rw [role] at is; cases is), fun v is => ?_⟩
      cases inside : p.inside with
      | none =>
        rw [inside] at is
        change q.caller = _ at is
        rw [plain] at is
        cases is
      | some w =>
        rw [inside] at is
        change (w.next q).caller = _ at is
        rw [next_caller w plain] at is
        cases is
        exact ⟨q, plain, rfl⟩

private theorem onto_goes {G : SourcePt → Prop} {ctl : Control SourcePt} (onto : ctl.Onto G) :
    waits ctl = true → ∀ n ∈ ctl.continuations, G n := by
  intro wait n mem
  cases ctl <;> first
    | exact absurd wait Bool.false_ne_true
    | (obtain rfl := List.mem_singleton.mp mem; first | exact onto | exact onto.2)

variable {c : SiteCode} {ty : SourceTyping} {pt : SourcePt} {act : ActId}

private theorem plain_waits (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source) (steady : Steady c.base.source pt) :
    RowFinishes (fun ctl => waits ctl = true → ∀ n ∈ ctl.continuations, n.caller = none) (c.plainRow pt act) :=
  c.plainRow_finishes pt act
    ((sourceRow_onward accepts texts steady).mono fun _ h wait n mem => (onto_goes h.2 wait n mem).1)
    (fun _ wait => absurd wait Bool.false_ne_true) (fun _ _ _ _ wait => absurd wait Bool.false_ne_true)

/-- A row after which a strand can wait goes on in the code of its own point. -/
theorem row_near (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source) (good : c.Good pt) :
    RowFinishes (fun ctl => waits ctl = true → ∀ n ∈ ctl.continuations, Near pt n) (Code.rowAt c pt act) := by
  show RowFinishes _ (c.rowAt pt act)
  cases site : c.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _ fun wait => absurd wait Bool.false_ne_true
      | exact .finish _ fun _ n mem => by
          obtain rfl := List.mem_singleton.mp mem
          exact near_back pt rfl
      | exact readRefs_finishes _ (fun _ => .finish _ fun wait => absurd wait Bool.false_ne_true) _ _
      | split
  | none =>
    unfold SiteCode.Good at good
    cases role : pt.caller with
    | none =>
      simp only [role] at good
      simp only [SiteCode.rowAt, site, role]
      refine (plain_waits accepts texts good).mono fun ctl h wait n mem => ?_
      have plain := h wait n mem
      exact ⟨fun _ => plain, fun _ is => (by rw [role] at is; cases is), fun _ is => (by
        rw [plain] at is
        cases is)⟩
    | some r =>
      have source : RowFinishes (fun ctl => waits ctl = true → ∀ n ∈ ctl.continuations, Near pt n)
          (sourceRowOf c.base.params c.base.source posInfo pt act) := by
        unfold sourceRowOf sourceRowWith
        rw [role]
        exact .outside _
      cases r with
      | call a =>
        simp only [SiteCode.rowAt, site, role]
        split
        · split
          · exact .finish _ fun wait => absurd wait Bool.false_ne_true
          · split
            · exact memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ wait => absurd wait Bool.false_ne_true
            · exact source
        · exact source
      | member w =>
        simp only [role] at good
        simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte]
        split
        · exact w.handBack_finishes act fun wait => absurd wait Bool.false_ne_true
        · rename_i on
          refine w.row_finishes act (fun ctl h wait n mem => ?_)
            (plain_waits (c := c.marking) (marking_accepts accepts) (RowReasons.marking_texts texts)
              (good.2 (by simpa using on)).1)
          cases ctl <;> first
            | exact absurd wait Bool.false_ne_true
            | (obtain rfl := List.mem_singleton.mp mem
               exact near_next role (h rfl _ List.mem_cons_self))
      | launch _ _ _ =>
        simp only [SiteCode.rowAt, site, role]
        exact source

/-- **A waiting strand goes on in the code its frame stands in.** -/
theorem waiting_near {b : Started SiteCode} {env : Env} {m : Machine SourcePt} (I : CalleeRows.Inputs b ty)
    (reach : Reaches b env (Machine.start b) m) {st : Strand SourcePt} (mem : st ∈ m.strands)
    {g : Frame SourcePt} {fs : List (Frame SourcePt)} (frames : st.frames = g :: fs) {next : SourcePt}
    (on : st.mode.onward = some next) : Near g.point next := by
  have settle := siteCode_rowsSettle (c := b) I.accepts I.formed (sitesFollow_of_formed I.formed) I.texts I.once
  refine waited (near := Near) (fun _ n near => ⟨id, fun _ is => is, near.within⟩) ?_ reach st mem g fs next frames on
  intro u before x old f callers store evs ctl ran wait n goes
  have good : b.code.Good f.point :=
    (SourceStops.settled settle before x old).1 f (by rw [ran.frames]; exact List.mem_cons_self)
  exact own_execRow_finishes x.reach (row_near (c := b.code) (act := f.act) I.accepts I.texts good) ran.row wait n goes

#print axioms waitedAfter
#print axioms waited
#print axioms row_near
#print axioms waiting_near

end Kernel.WaitingPoints
