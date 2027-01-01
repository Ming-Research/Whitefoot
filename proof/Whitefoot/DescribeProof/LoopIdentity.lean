module

public import Whitefoot.DescribeProof.LoopSteps

/-! The identity of a member stays at its installed depth until the stack
first drops below it. Use the saved continuation during waits. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

open ReadyArrivalsProof MemberStacks

abbrev Tag := ActId × StrandId × Option MemberAt

def tag (f : Frame SourcePt) : Tag := (f.act, f.origin, f.point.inside)

def view (mode : Mode SourcePt) (fs : List (Frame SourcePt)) : List Tag :=
  match mode with
  | .run => fs.map tag
  | .joining _ _ q | .host _ _ _ q _ | .atomic _ _ _ q =>
    match fs with
    | [] => []
    | f :: rest => (f.act, f.origin, q.inside) :: rest.map tag

theorem size (mode : Mode SourcePt) (fs : List (Frame SourcePt)) :
    (view mode fs).length = fs.length := by
  cases mode <;> cases fs <;> simp [view]

def continues (inside : Option MemberAt) : Control SourcePt → Prop
  | .tail q _ _ => inside = none ∧ q.inside = none
  | .ret _ | .endExecution .. => True
  | .goto q | .call _ _ _ q | .start _ _ _ q _ | .join q | .joinOne _ q
  | .overlap _ _ q | .create _ _ _ _ q | .share _ _ q | .close _ _ q
  | .scopeExit _ _ q | .atomicBegin _ _ q | .atomicEnd q | .host _ _ _ _ _ q
  | .input _ q => q.inside = inside

private theorem memberRow (w : MemberAt) (a : ActId) (r : Row SourcePt) :
    RowFinishes (continues (some w)) (w.row a r) := by
  induction r with
  | read p k ih => exact .read _ _ ih
  | consume p k mark ih => exact .consume _ _ ih
  | write p v r ih => exact .write _ _ _ ih
  | claim p u k ih => exact .claim _ _ _ ih
  | outside why => exact .outside _
  | finish c =>
    cases c
    case tail => exact .outside _
    all_goals exact .finish _ (by first | exact next_inside _ _ | exact True.intro)

variable {b : Started SiteCode} {env : Env} {m n : Machine SourcePt} {s : StrandId}
  {x y : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {e : List Effect} {ctl : Control SourcePt}

private theorem atSite {site_ : SourceSite} (site : b.code.siteAt f.point = some site_) :
    RowFinishes (continues f.point.inside) (b.code.rowAt f.point f.act) := by
    have back : ∀ q : SourcePt, q.caller = none → (backTo f.point.inside q).inside = f.point.inside :=
      fun q h => (back_inside f.point.inside h).1
    simp only [SiteCode.rowAt, site]
    unfold siteRow
    split
    · exact .outside _
    split
    · split
      rotate_left
      · exact readRefs_finishes (Q := continues f.point.inside)
          (k := fun refs => .finish (.goto {f.point with caller := some (.launch none refs f.point.inside)}))
          _ (fun refs => .finish _ rfl) _ _
      split
      · exact .outside _
      split
      · exact .outside _
      exact .finish _ (back _ rfl)
    · split
      · exact .finish _ (back _ rfl)
      · exact .outside _

def PlainRows (c : SiteCode) : Prop :=
  ∃ ty : SourceTyping, sourceRejections c.base.params c.base.source ty = [] ∧
    ReaderTexts c.base.params c.base.source ∧ ty.SettlesAsRows c.base.params c.base.source

open RowReasons SourceJoins

private theorem plainInside (good : b.code.Good f.point) {t : Store} {events : List RowEvent}
    (row : execRow x.reach (Code.rowAt b f.point f.act) m.store [] = .ok t events ctl)
    (ok : PlainRows b.code) (inside : f.point.inside = none) : continues none ctl := by
  obtain ⟨ty, accepts, texts, once⟩ := ok
  cases site : b.code.siteAt f.point with
  | some site_ =>
    rw [← inside]
    exact own_execRow_finishes x.reach (atSite (b := b) (f := f) site) row
  | none =>
    cases role : f.point.caller with
    | none =>
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) = b.code.plainRow f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site, role]
      rw [at_] at row
      have ends := (plainRow_ends texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) f.act).exec row
      have bare : ∀ q, Bare b.code q → q.inside = none := by
        intro q h
        rcases h with plain | ⟨_, _, plain, _⟩ <;> simp [SourcePt.inside, plain]
      cases ctl <;> simp only [Control.Settled, continues] at ends ⊢
      all_goals first | trivial | exact bare _ ends | exact bare _ ends.2 | exact ⟨True.intro, bare _ ends⟩
    | some r =>
      cases r with
      | call a =>
        rcases call_row accepts texts once good role row with rfl | ⟨entry, args, g, rfl, _⟩
        · exact True.intro
        · rfl
      | launch => simp [SiteCode.Good, role, site] at good
      | member => simp [SourcePt.inside, role] at inside

theorem keepsInside (placed : b.code.Placed f.point) {t : Store} {events : List RowEvent}
    (row : execRow x.reach (Code.rowAt b f.point f.act) m.store [] = .ok t events ctl)
    (w : MemberAt) (inside : f.point.inside = some w) : continues (some w) ctl := by
  refine own_execRow_finishes (Q := continues (some w)) x.reach ?_ row
  change RowFinishes _ (b.code.rowAt f.point f.act)
  cases site : b.code.siteAt f.point with
  | some site_ =>
    rw [← inside]
    exact atSite (b := b) (f := f) site
  | none =>
    unfold SiteCode.Placed at placed
    cases role : f.point.caller with
    | none => simp [SourcePt.inside, role] at inside
    | some r =>
      cases r with
      | call => simp [SourcePt.inside, role] at inside
      | launch => simp [role, site] at placed
      | member v =>
        simp only [SourcePt.inside, role, Option.some.injEq] at inside
        subst v
        simp only [role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte]
        split
        · exact w.handBack_finishes _ True.intro
        · exact memberRow _ _ _

/-- A step can pop one frame, or suspend the running frame under any
number of new frames. A member cannot make a self-tail transfer. -/
inductive Move (strict : Prop) : List Tag → List Tag → Prop
  | same (xs) : Move strict xs xs
  | pop (a xs) : Move strict (a :: xs) xs
  | push (a b : Tag) (xs pre : List Tag) (keep : ∀ w, a.2.2 = some w → b = a)
      (plain : strict → a.2.2 = none → b.2.2 = none) :
      Move strict (a :: xs) (pre ++ b :: xs)

private theorem emitEnd (u : Machine SourcePt) (id : StrandId) (ks : List EvKind) :
    (u.emit id ks).ended = u.ended := by unfold Machine.emit; split <;> rfl

def Changes (strict : Prop) (before : List Tag) (id : StrandId) (u : Machine SourcePt) :=
  u.ended.isSome = true ∨ ∃ M z, u = Machine.setStrand M z ∧ z.id = id ∧ Move strict before (view z.mode z.frames)

private theorem rowMove {strict : Prop} {accs : List Access} {eff : List Effect}
    (mode : x.mode = .run) (frames : x.frames = f :: fs)
    (keep : ∀ w, f.point.inside = some w → continues (some w) ctl)
    (plain : strict → f.point.inside = none → continues none ctl)
    (h : applyControl env m x f fs ctl accs eff = .next n e) :
    Changes strict (tag f :: fs.map tag) x.id n := by
  cases ctl <;> simp only [applyControl] at h <;> repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; left; rw [emitEnd]; rfl)
    | (cases h; left; show (Machine.emit _ _ _).ended.isSome = true; rw [emitEnd]; rfl)
    | (cases h
       refine .inr ⟨_, _, rfl, rfl, ?_⟩
       simp only [mode, frames, view, List.map_append, List.map_cons, List.map_nil]
       first
         | exact .pop _ _
         | refine Move.push _ _ _ [] ?_ ?_
         | refine Move.push _ _ _ [_] ?_ ?_
         | refine Move.push _ _ _ _ ?_ ?_)
  all_goals
    first
      | (intro w hw
         change f.point.inside = some w at hw
         have same := keep w hw
         simp only [continues] at same <;> first | cases same.1 | simp only [tag, same, hw])
      | (intro ok hw
         have same := plain ok hw
         simp only [continues] at same
         first | exact same | exact same.2)

private theorem resumeMove {strict : Prop} {z : Strand SourcePt} {q : SourcePt} {u : Machine SourcePt}
    (mode : z.mode = .run) :
    Changes strict (view (.joining [] [] q) z.frames) z.id (u.setStrand (z.goto q)) := by
  refine .inr ⟨_, _, rfl, ?_, ?_⟩
  · unfold Strand.goto
    split <;> rfl
  · unfold Strand.goto
    cases fr : z.frames <;> simp only [mode, view, fr, List.map_nil, List.map_cons, tag] <;> exact .same _

private theorem strandMove (settle : RowsSettle b b.code.Good)
    (reach : Reaches b env (Machine.start b) m) (look : m.strand? s = some x)
    (h : stepStrand b env m s = .next n e) : Changes (PlainRows b.code) (view x.mode x.frames) x.id n := by
  obtain ⟨open_, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape h
  obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
  cases hp : x'.pending with
  | cons p rest =>
    rw [stepStrand_pending open_ look active room hp] at h
    cases p <;> simp only [pendingStep] at h <;> repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact .inr ⟨_, _, rfl, rfl, .same _⟩)
  | nil =>
    simp only [stepStrand, open_, look, active, room, hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : x'.mode with
    | run =>
      simp only [hm] at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i g callers fr
        have fr : x'.frames = g :: callers := fr
        have good := (SourceStops.settled settle reach x' (List.mem_of_find?_eq_some look)).1 g
          (by rw [fr]; exact List.mem_cons_self)
        split at h
        · cases h
        · rename_i row
          dsimp only at h
          rw [fr]
          obtain ⟨stamp, windows, h⟩ := Machine.stamped h
          exact rowMove (x := { Launch.tick x' with mode := .run, completed := false, pending := [], windows }) rfl fr (keepsInside (f := g) (b := b) (m := m) (x := x') good.placed row)
            (plainInside (b := b) (f := g) (m := m) (x := x') good row) h
    | joining ids cells next =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact resumeMove (q := next)
             (z := { Launch.tick x' with mode := .run, completed := false, pending := [] }) rfl)
    | host k dest writes next produced =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact resumeMove (q := next)
             (z := { Launch.tick x' with mode := .run, completed := false, pending := [] }) rfl)
    | atomic o hd seen next =>
      simp only [hm, atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact .inr ⟨_, _, rfl, rfl, .same _⟩)
        | (cases h
           exact resumeMove (q := next)
             (z := { Launch.tick x' with mode := .run, completed := false, pending := [], holding := hd.held o, readOnly := hd.readOnly }) rfl)

theorem stepMove {src : StepSource} (settle : RowsSettle b b.code.Good)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some n)
    (live : n.ended = none) (get : m.strand? s = some x) (found : n.strand? s = some y) :
    Move (PlainRows b.code) (view x.mode x.frames) (view y.mode y.frames) := by
  cases src with
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended
  | strand t =>
    by_cases same : s = t
    · subst t
      have taken : stepBy b env m s = some n := step
      obtain ⟨u, eff, raw⟩ := stepBy_next taken
      simp only [stepBy, raw] at taken
      split at taken
      · obtain rfl := Option.some.inj taken
        rcases strandMove settle reach get raw with done | ⟨M, z, rfl, id_, kept⟩
        · have end_ : u.ended = none := live
          rw [end_] at done
          cases done
        have mem : y ∈ Strands.setL M.strands z :=
          (Strands.strandAt_some (xs := Strands.setL M.strands z) found).1
        have tid : y.id = s := strand?_id found
        have zid : z.id = s := id_.trans (strand?_id get)
        obtain ⟨other, _, eq⟩ := List.mem_map.mp mem
        split at eq
        · rw [← eq]
          exact kept
        · rename_i no
          rw [← eq] at tid
          exact absurd (by simpa using tid.trans zid.symm) no
      · cases taken
    · rw [StrandSteps.otherFound reach step get same found] at found
      cases found
      exact .same _
  | host t =>
    by_cases same : s = t
    · subst t
      obtain ⟨st, k, dest, writes, next, u, _, seen, _, mode, made, rfl⟩ := Strands.stepAt_host step
      obtain rfl := Option.some.inj (seen.symm.trans get)
      have kept : u.strand? s = some st := by
        unfold Machine.strand?
        rw [Strands.produce_strands made]
        exact get
      have sid : st.id = s := strand?_id get
      have back := FrameStep.strand?_setStrand_self u
        (st := {st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k))}) sid kept
      have found := Option.some.inj (back.symm.trans found)
      cases found
      rw [mode]
      exact .same _
    · rw [StrandSteps.otherFound reach step get same found] at found
      cases found
      exact .same _

theorem Move.keeps {strict : Prop} {u v tail : List Tag} {a : Tag} {w : MemberAt}
    (move : Move strict u v) (member : a.2.2 = some w)
    (sub : a :: tail <:+ u) (deep : tail.length < v.length) : a :: tail <:+ v := by
  cases move with
  | same => exact sub
  | pop =>
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · cases eq
      exact absurd deep (Nat.lt_irrefl _)
    · exact sub
  | push b c xs pre keep _ =>
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · cases eq
      rw [keep _ member]
      exact List.suffix_append _ _
    · exact (sub.trans (List.suffix_cons _ _)).trans (List.suffix_append _ _)

variable {ms : History} {i j k : Nat} {d : Range} {st : Strand SourcePt}
  {g : Frame SourcePt} {next : SourcePt} {w : MemberAt}

private theorem stays {a : Tag} {tail : List Tag}
    (settle : RowsSettle b b.code.Good) (run : RunTo b env ms i)
    (live : (ms i).ended = none) (lt : j < i) (member : a.2.2 = some w)
    (start : ∃ z, (ms (j+1)).strand? s = some z ∧ a :: tail <:+ view z.mode z.frames)
    (deep : ∀ l, j < l → l ≤ i → ∀ z, (ms l).strand? s = some z → tail.length < z.frames.length) :
    ∃ z, (ms i).strand? s = some z ∧ a :: tail <:+ view z.mode z.frames := by
  have le : j+1 ≤ i := lt
  clear lt
  induction le with
  | refl => exact start
  | @step p le ih =>
    obtain ⟨src, step⟩ := run.2 p (Nat.lt_succ_self p)
    obtain ⟨z, get, sub⟩ := ih (run.before (Nat.le_succ p)) (running_of_stepAt step)
      (fun l h lte => deep l h (Nat.le_succ_of_le lte))
    have reach := run.started (Nat.le_succ p)
    obtain ⟨z', found, _⟩ := StrandSteps.stepCount reach step get
    refine ⟨z', found, (stepMove settle reach step live get found).keeps member sub ?_⟩
    rw [size]
    exact deep _ (Nat.lt_succ_of_lt le) (Nat.le_refl _) z' found

theorem rangeMember (site : SourceSite) (fn : SourceFn) (pi : PosInfo) (first : Arrival)
    (lo hi : Int) (starter : Frame SourcePt) :
    (rangeOf site fn starter pi first lo hi).entry.inside =
      some (loopMember site.fn fn starter.point.inside starter.act site.first pi
        (starter.point.refs.map Prod.fst)) := next_inside _ _

/-- Recover the active frame's identity at any return to its installed
depth before that depth has been popped, including after a callee returns. -/
theorem Installed.identity (h : Installed d (ms j) (ms (j+1)) st g next fs)
    (settle : RowsSettle b b.code.Good) (run : RunTo b env ms i)
    (live : (ms i).ended = none) (lt : j < i) (index : k < d.size)
    (member : d.entry.inside = some w)
    (get : (ms i).strand? st.id = some x) (mode : x.mode = .run)
    {rest : List (Frame SourcePt)} (frames : x.frames = f :: rest) :
    let base := ((ms j).counts g.origin).started
    let pending := d.remaining g.origin base ({g with point := next} :: fs) (k+1)
    (∀ l, j < l → l < i → ∀ z, (ms l).strand? st.id = some z → pending.length < z.frames.length) →
    rest.length = pending.length →
    f.act = (d.child g.origin base k).act ∧ f.origin = (d.child g.origin base k).origin ∧
    f.point.inside = some w := by
  intro base pending deep depth
  let a := tag (d.child g.origin base k)
  have start : ∃ z, (ms (j+1)).strand? st.id = some z ∧ a :: pending.map tag <:+ view z.mode z.frames := by
    refine ⟨_, h.left, ?_⟩
    let tail := {g with point := next} :: fs
    have sub : d.remaining g.origin base tail k <:+ d.stack g.origin base ++ tail := by
      refine ⟨(d.stack g.origin base).take k, ?_⟩
      rw [Range.remaining, ← List.append_assoc, List.take_append_drop]
    rw [d.splitAt g.origin base tail index] at sub
    change _ <:+ view st.mode (d.stack g.origin base ++ tail)
    rw [h.mode]
    exact sub.map tag
  have keeps : ∀ l, j < l → l ≤ i → ∀ z, (ms l).strand? st.id = some z →
      (pending.map tag).length < z.frames.length := by
    intro l jl li z found
    rw [List.length_map]
    rcases Nat.eq_or_lt_of_le li with rfl | earlier
    · rw [get] at found
      cases found
      rw [frames, List.length_cons, depth]
      exact Nat.lt_succ_self _
    · exact deep l jl earlier z found
  obtain ⟨z, found, sub⟩ := stays settle run live lt (a := a) member start keeps
  rw [get] at found
  cases found
  rw [mode, frames, view, List.map_cons] at sub
  have eq := sub.eq_of_length (by simp [depth])
  have same := (List.cons.inj eq).1
  have result := Prod.mk.inj (show (f.act, f.origin, f.point.inside) = a from same.symm)
  exact ⟨result.1, (Prod.mk.inj result.2).1, (Prod.mk.inj result.2).2.trans member⟩

#print axioms Installed.identity

end Kernel.DescribeProof.Loop
