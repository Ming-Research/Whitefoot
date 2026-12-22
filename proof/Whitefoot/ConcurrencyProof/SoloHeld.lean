import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.ReplaySteps
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
import Whitefoot.ConcurrencyProof.MemberOtherSteps
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.OwnProofs.Strands

/-! # Objects a member reaches through a statement live while it runs alone (#1629)

A member reaches an object through a statement in one of two ways. Its own
atomic statement holds the object, or has begun on it. Or the member inherits
the object its starter's statement holds (`within`), which another strand
holds.

At the member's actual launch, the ordinary run's invariant gives both facts
(`Ordinary.AtPoint`): the inherited objects are live, and each is held by a
strand. That strand is not the member, which holds nothing when it is born.

Run alone, only the member steps. A step keeps the record of every other
strand, so the holder keeps holding. A step of the member sets its own record
so that it holds or begins on an object only if it already held or had begun
on it, or if the object had a handle when the step began (`ownStep`). An
object some strand holds counts that strand as one of its handles
(`handlesHeld`), and a live object with a handle does not end its life in one
step (`OtherStep.Life`).
-/

namespace Kernel
namespace SoloHeld

open Strands (setL strandAt)

variable {C P : Type}

/-- Strand `t` holds `o` through its own atomic statement, or has begun one
on it. -/
abbrev Holds (t : Strand P) (o : ObjId) : Prop := o ∈ t.holding ∨ t.mode.begun o = true

/-- Object `o` exists at `u` and has a handle. -/
abbrev Counted (u : Machine P) (o : ObjId) : Prop := ∃ ob, u.obj? o = some ob ∧ ob.handles ≠ 0

/-- Object `o` exists at `u` and its life has not ended. -/
abbrev Alive (u : Machine P) (o : ObjId) : Prop := ∃ ob, u.obj? o = some ob ∧ ob.live = true

/-- What the record `X` that a strand's step sets keeps of its record `x` at
the machine `u` the step is taken from: the same inherited objects, and an
object it holds or has begun on is one the old record held or had begun on,
or one that had a handle at `u`. -/
structure Follows (u : Machine P) (x X : Strand P) : Prop where
  within : X.within = x.within
  holds : ∀ o, Holds X o → Holds x o ∨ Counted u o

theorem Follows.refl (u : Machine P) (x : Strand P) : Follows u x x :=
  ⟨rfl, fun _ h => Or.inl h⟩

theorem Follows.of {u : Machine P} {x X : Strand P} (w : X.within = x.within)
    (held : ∀ o ∈ X.holding, Holds x o) (begun : ∀ o, X.mode.begun o = true → Holds x o ∨ Counted u o) :
    Follows u x X :=
  ⟨w, fun o h => Or.elim h (fun m => Or.inl (held o m)) (begun o)⟩

/-- A record that holds the same objects and begins on none the old one had
not begun on. -/
theorem Follows.keep {u : Machine P} {x X : Strand P} (w : X.within = x.within)
    (h : X.holding = x.holding) (b : ∀ o, X.mode.begun o = true → x.mode.begun o = true) :
    Follows u x X :=
  Follows.of w (fun o m => Or.inl (by rw [← h]; exact m)) (fun o hb => Or.inl (Or.inr (b o hb)))

/-- A record that holds the same objects and has begun on none. -/
theorem Follows.idle {u : Machine P} {x X : Strand P} (w : X.within = x.within)
    (h : X.holding = x.holding) (b : ∀ o, X.mode.begun o = false) : Follows u x X :=
  Follows.of w (fun o m => Or.inl (by rw [← h]; exact m)) (fun o hb => by rw [b o] at hb; cases hb)

/-! ## Records by identity -/

/-- The record a step sets at a strand list where its identity has one. -/
theorem settle {m₂ : Machine P} {L : List (Strand P)} {X y x' : Strand P} {s : StrandId}
    (hs : m₂.strands = setL L X) (hL : strandAt L s = some y) (hid : y.id = X.id)
    (look : m₂.strand? s = some x') : x' = X := by
  have here : m₂.strand? s = some X := by
    show strandAt m₂.strands s = some X
    rw [hs]
    exact Strands.strandAt_setL_self hL hid
  exact Option.some.inj (look.symm.trans here)

/-- The record of a strand list a step leaves as it was. -/
theorem unchanged {m₂ : Machine P} {L : List (Strand P)} {y x' : Strand P} {s : StrandId}
    (hs : m₂.strands = L) (hL : strandAt L s = some y) (look : m₂.strand? s = some x') : x' = y := by
  have here : m₂.strand? s = some y := by
    show strandAt m₂.strands s = some y
    rw [hs]
    exact hL
  exact Option.some.inj (look.symm.trans here)

/-- The record set over a machine that has one at the same identity. -/
theorem setStrand_lookup {M : Machine P} {X y x' : Strand P} {s : StrandId}
    (look : (M.setStrand X).strand? s = some x') (hM : M.strand? s = some y) (hid : X.id = s) : x' = X :=
  Option.some.inj (look.symm.trans (FrameStep.strand?_setStrand_self M hid hM))

/-- The members of a taken site are new strands after the old ones. -/
theorem launch_keeps {s : StrandId} {y : Strand P} (z o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), m.strand? s = some y →
      (startMembers m z o site cells r i entries).1.strand? s = some y
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    refine launch_keeps z o site cells r rest _ (i + 1) ?_
    obtain ⟨w, e, _⟩ := OwnStep.startNext_strands m z o site cells r i entry args
    show (startNext m z o site cells r i entry args).strands.find? (·.id == s) = some y
    rw [e]
    exact FrameStep.find?_append_some h

theorem goto_id (t : Strand P) (n : P) : (t.goto n).id = t.id := by
  unfold Strand.goto; split <;> rfl

theorem goto_within (t : Strand P) (n : P) : (t.goto n).within = t.within := by
  unfold Strand.goto; split <;> rfl

theorem goto_holding (t : Strand P) (n : P) : (t.goto n).holding = t.holding := by
  unfold Strand.goto; split <;> rfl

theorem goto_mode (t : Strand P) (n : P) : (t.goto n).mode = t.mode := by
  unfold Strand.goto; split <;> rfl

theorem begun_atomic {o o' : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P}
    (hb : (Mode.atomic o h seen next : Mode P).begun o' = true) : o' = o := by
  simp only [Mode.begun, beq_iff_eq] at hb
  exact hb.symm

/-! ## Handles before a row's control -/

private theorem lookupSet {m : Machine P} {o q : ObjId} {ob : Obj} (ho : m.obj? o = some ob) (v : Obj) :
    (m.setObj q v).obj? o = some (if o = q then v else ob) := by
  let update := fun (p : ObjId × Obj) => if p.1 == q then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o) ∘ update) = (fun p => p.1 == o) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj? at ho
  cases hf : m.objects.find? (·.1 == o) with
  | none => simp [hf] at ho
  | some p =>
    obtain ⟨i, x⟩ := p
    have hi : i = o := by simpa using List.find?_some hf
    subst i
    simp [hf] at ho
    subst x
    by_cases h : o = q <;> simp [update, h]

theorem handles_setObj {m : Machine P} {w : ObjId} {ob : Obj} (found : m.obj? w = some ob) (v : Obj)
    (same : v.handles = ob.handles) (o : ObjId) :
    ((m.setObj w v).obj? o).map Obj.handles = (m.obj? o).map Obj.handles := by
  by_cases e : o = w
  · subst e
    rw [lookupSet found v, found]
    simp [same]
  · rw [FrameStep.obj?_setObj_other m v e]

/-- Counting a cell's claims changes no object's handles. -/
theorem handles_noteClaims : ∀ (accs : List Access) (m : Machine P) (o : ObjId),
    ((m.noteClaims accs).obj? o).map Obj.handles = (m.obj? o).map Obj.handles
  | [], _, _ => rfl
  | a :: as, m, o => by
    have ih := handles_noteClaims as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> first | rfl | (rename_i found; exact handles_setObj found _ (by rfl) o)

theorem obj?_emit (m : Machine P) (s : StrandId) (ks : List EvKind) (o : ObjId) :
    (m.emit s ks).obj? o = m.obj? o := by
  unfold Machine.emit; split <;> rfl

theorem counted_of_handles {A B : Machine P} {o : ObjId}
    (h : (A.obj? o).map Obj.handles = (B.obj? o).map Obj.handles) (c : Counted A o) : Counted B o := by
  obtain ⟨ob, found, nz⟩ := c
  rw [found] at h
  cases hb : B.obj? o with
  | none => rw [hb] at h; simp at h
  | some ob' =>
    rw [hb] at h
    refine ⟨ob', hb, fun z => nz ?_⟩
    simp at h
    omega

/-- An atomic statement begins only on an object that has a handle. -/
theorem begin_counted {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {accs : List Access} {eff e : List Effect} {o : ObjId} {hd : Atomic}
    {n : P} (h : applyControl env m1 st f callers (.atomicBegin o hd n) accs eff = .next m₂ e) :
    Counted m1 o := by
  simp only [applyControl] at h
  split at h
  · cases h
  · split at h
    · rename_i _ hb
      unfold beginStatement at hb
      split at hb
      · rename_i ob found
        split at hb
        · rename_i positive
          exact ⟨ob, found, by simpa using positive⟩
        · cases hb
      · cases hb
    · cases h

/-- A step of a strand waiting at an atomic statement on `o` reads a word of
its guard or tries it again, waiting on `o` still, or takes effect, holding
`o` and running. -/
theorem atomic_record [Code C P] {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId}
    {st : Strand P} {e : List Effect} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (hend : m.ended = none) (hs : m.strand? s = some st) (hc : st.completed = false)
    (hx : m.exhausted env = false) (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ X : Strand P, m₂.strands = setL m.strands X ∧ (X.id = st.id ∧ X.within = st.within ∧
      (∀ o', o' ∈ X.holding → o' ∈ st.holding ∨ o' = o) ∧ ∀ o', X.mode.begun o' = true → o' = o) := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  simp only [atomicStep] at h
  split at h
  · split at h
    · cases h
      exact Strands.pick (Machine.emit_strands _ _ _)
        ⟨rfl, rfl, fun _ m => Or.inl m, fun _ hb => begun_atomic hb⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        refine Strands.pick (Machine.emit_strands _ _ _) ⟨by rw [goto_id], by rw [goto_within], ?_, ?_⟩
        · intro o' m
          rw [goto_holding] at m
          exact Or.inr (List.mem_singleton.mp m)
        · intro o' hb
          rw [goto_mode] at hb
          simp [Mode.begun] at hb
      · split at h
        · cases h
          exact Strands.pick rfl ⟨rfl, rfl, fun _ m => Or.inl m, fun _ hb => begun_atomic hb⟩
        · cases h

/-! ## A step of the strand itself -/

/-- The record a strand's step sets follows its record before the step. -/
theorem ownStep [Code C P] {c : C} {env : Env} {u u' : Machine P} {s : StrandId} {x x' : Strand P}
    (step : stepBy c env u s = some u') (look : u.strand? s = some x) (look' : u'.strand? s = some x') :
    Follows u x x' := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw, ReplaySteps.commit_strand] at look'
  obtain ⟨hend, ⟨t₀, look₀, active₀⟩, room⟩ := stepStrand_next_shape raw
  have active : x.completed = false := by
    rw [← Option.some.inj (look₀.symm.trans look)]
    exact active₀
  cases hp : x.pending with
  | cons p rest =>
    rw [stepStrand_pending hend look active room hp] at raw
    rcases ReplaySteps.pending_strands raw with ⟨pend, _, _, hs⟩ | ⟨act, _, hs⟩
    · obtain rfl := settle hs look rfl look'
      exact Follows.keep rfl rfl (fun _ hb => hb)
    · obtain rfl := settle hs look rfl look'
      exact Follows.keep rfl rfl (fun _ hb => hb)
  | nil =>
    cases hm : x.mode with
    | joining ids cells next =>
      have hs := ReplaySteps.joining_strands hend look active room hp hm raw
      obtain rfl := settle hs look (by rw [goto_id]) look'
      exact Follows.idle (by rw [goto_within]) (by rw [goto_holding])
        (fun _ => by rw [goto_mode]; rfl)
    | host k dest writes next produced =>
      have hs := ReplaySteps.resume_strands hend look active room hp hm raw
      obtain rfl := settle hs look (by rw [goto_id]) look'
      exact Follows.idle (by rw [goto_within]) (by rw [goto_holding])
        (fun _ => by rw [goto_mode]; rfl)
    | atomic o hd seen next =>
      obtain ⟨X, hs, hid, hw, hh, hb⟩ := atomic_record hend look active room hp hm raw
      obtain rfl := settle hs look hid.symm look'
      have hx : Holds x o := Or.inr (by rw [hm]; simp [Mode.begun])
      exact Follows.of hw (fun o' m => Or.elim (hh o' m) Or.inl (fun eq => by rw [eq]; exact hx))
        (fun o' b => Or.inl (by rw [hb o' b]; exact hx))
    | run =>
      rw [stepStrand_row hend look active room hp hm] at raw
      unfold rowStep at raw
      split at raw
      · cases raw
      · rename_i f' fs' _
        split at raw
        · cases raw
        · rename_i store evs ctl _
          obtain ⟨M1, accs, eff, hM1s, hM1o, raw⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = u.strands ∧
              (∀ o, (M1.obj? o).map Obj.handles = (u.obj? o).map Obj.handles) ∧
              applyControl env M1 { x with steps := x.steps + 1 } f' fs' ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by simp only [handles_noteClaims, obj?_emit] <;> rfl, raw⟩
          have hL : strandAt M1.strands s = some x := by rw [hM1s]; exact look
          cases ctl with
          | goto n =>
            obtain rfl := settle (Strands.goto_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | call entry args dests resume =>
            obtain rfl := settle (Strands.call_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | ret results =>
            rcases Strands.ret_strands raw with same | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩ | ⟨_, _, _, hs⟩
            · obtain rfl := unchanged same hL look'
              exact Follows.refl u _
            · obtain rfl := settle hs hL rfl look'
              exact Follows.keep rfl rfl (fun _ hb => hb)
            · obtain rfl := settle hs hL rfl look'
              exact Follows.keep rfl rfl (fun _ hb => hb)
            · obtain rfl := settle hs hL rfl look'
              exact Follows.keep rfl rfl (fun _ hb => hb)
          | tail entry args rel =>
            obtain rfl := settle (ReplaySteps.tail_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | start entry args dest next walk =>
            obtain ⟨S, hs, _⟩ := Strands.start_strands raw
            obtain rfl := settle hs (Strands.strandAt_append_some hL) rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | join next =>
            obtain rfl := settle (Strands.join_strands raw) hL rfl look'
            exact Follows.idle rfl rfl (fun _ => rfl)
          | joinOne dest next =>
            obtain ⟨_, _, _, _, _, hs⟩ := Strands.joinOne_strands raw
            obtain rfl := settle hs hL rfl look'
            exact Follows.idle rfl rfl (fun _ => rfl)
          | overlap members cells next =>
            by_cases ord : env.overlap f'.origin (M1.counts f'.origin).sites = true
            · simp only [applyControl] at raw
              split at raw
              · cases raw
                obtain rfl := setStrand_lookup look'
                  (launch_keeps _ _ _ _ _ _ _ _ (by
                    unfold Machine.strand?
                    rw [Strands.setCounts_strands, hM1s]
                    exact look)) (by show x.id = s; exact ReplaySteps.foundId look)
                exact Follows.idle rfl rfl (fun _ => rfl)
              · contradiction
            · obtain rfl := settle (ReplaySteps.inOrder_strands (Bool.eq_false_iff.mpr ord) raw) hL rfl look'
              exact Follows.keep rfl rfl (fun _ hb => hb)
          | create kind walk value dest next =>
            obtain rfl := settle (Strands.ctlCreate_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | share o dest next =>
            obtain rfl := settle (Strands.ctlShare_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | close handle dest next =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.close_strands raw
            obtain rfl := settle hs hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | scopeExit ends rel next =>
            obtain rfl := settle (ReplaySteps.scopeExit_exact raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | atomicBegin o hd next =>
            have counted := counted_of_handles (hM1o o) (begin_counted raw)
            obtain ⟨_, hs⟩ := Strands.ctlAtomicBegin_strands raw
            obtain rfl := settle hs hL rfl look'
            refine Follows.of rfl (fun o' m => Or.inl m) (fun o' hb => ?_)
            rw [begun_atomic hb]
            exact Or.inr counted
          | atomicEnd next =>
            obtain ⟨_, _, _, hs⟩ := ReplaySteps.atomicEnd_pend raw
            obtain rfl := settle hs hL rfl look'
            exact Follows.of rfl (fun o' m => by simp at m) (fun o' hb => Or.inl (Or.inr hb))
          | host fn args waits dest writes next =>
            cases hw : waits
            · obtain rfl := settle (ReplaySteps.hostNow_strands hw raw) hL rfl look'
              exact Follows.keep rfl rfl (fun _ hb => hb)
            · obtain ⟨X, hs, hid, hw', hh, hb⟩ : ∃ X : Strand P, m₂.strands = setL M1.strands X ∧
                  (X.id = x.id ∧ X.within = x.within ∧ X.holding = x.holding ∧
                    ∀ o, X.mode.begun o = false) := by
                subst hw
                simp only [applyControl] at raw
                repeat' split at raw
                all_goals first
                  | (cases raw; done)
                  | contradiction
                  | (cases raw
                     exact Strands.pick (by rw [Machine.emit_strands, Strands.setCounts_strands])
                       ⟨rfl, rfl, rfl, fun _ => rfl⟩)
              obtain rfl := settle hs hL hid.symm look'
              exact Follows.idle hw' hh hb
          | input dest next =>
            obtain rfl := settle (ReplaySteps.input_strands raw) hL rfl look'
            exact Follows.keep rfl rfl (fun _ hb => hb)
          | endExecution fn args status =>
            have hs : m₂.strands = M1.strands := by
              simp only [applyControl] at raw
              split at raw
              · cases raw
              · cases raw
                simp only [Strands.setCounts_strands, Machine.emit_strands]
            obtain rfl := unchanged hs hL look'
            exact Follows.refl u _

/-! ## Lifetimes across a step -/

/-- An object with a handle is live, and stays live across a step. -/
theorem keepCounted [Code C P] {c : C} {env : Env} {src : StepSource} {u u' : Machine P} {o : ObjId}
    (inv : OtherStep.Inv u) (step : stepAt c env u src = some u') (pos : Counted u o) : Alive u' o := by
  obtain ⟨ob, found, nz⟩ := pos
  have alive : ob.live = true := by
    cases h : ob.live
    · exact absurd (inv.dead o ob found h) nz
    · rfl
  have g := (OtherStep.Inv.step inv step).life o
  rw [found] at g
  cases h' : u'.obj? o with
  | none =>
    rw [h'] at g
    simp only [OtherStep.Progress] at g
  | some ob' =>
    rw [h'] at g
    simp only [OtherStep.Progress] at g
    refine ⟨ob', h', ?_⟩
    cases hl : ob'.live
    · rcases g.2.2.2 hl with d | z
      · rw [alive] at d
        cases d
      · exact absurd z nz
    · rfl

/-- A live object a strand holds or has begun on has a handle for that
strand (`handlesHeld`), so it stays live across a step. -/
theorem keepHeld [Code C P] {c : C} {env : Env} {src : StepSource} {u u' : Machine P} {o : ObjId}
    {t : Strand P} (inv : OtherStep.Inv u) (counted : HandlesCountedIn u)
    (step : stepAt c env u src = some u') (alive : Alive u o) (mem : t ∈ u.strands) (held : Holds t o) :
    Alive u' o := by
  obtain ⟨ob, found, live⟩ := alive
  refine keepCounted inv step ⟨ob, found, ?_⟩
  have n := counted o ob found live
  have present : t ∈ u.strands.filter (fun a => a.holding.contains o || a.mode.begun o) :=
    List.mem_filter.mpr ⟨mem, by simpa using (show o ∈ t.holding ∨ t.mode.begun o = true from held)⟩
  have positive := List.length_pos_of_mem present
  unfold handlesHeld at n
  omega

/-! ## Along the member's run alone -/

/-- What a member `y` keeps along its run alone, `w` the objects it inherited
at its launch: each object it holds or has begun on lives, its inherited
objects stay the same, and each of them lives, held by another strand whose
record stays the same. -/
structure Kept (y : StrandId) (w : List ObjId) (x : Machine P) : Prop where
  own : ∀ t, x.strand? y = some t → t.within = w ∧ ∀ o, Holds t o → Alive x o
  inherited : ∀ o ∈ w, Alive x o ∧ ∃ z : Strand P, x.strand? z.id = some z ∧ z.id ≠ y ∧ o ∈ z.holding

theorem Kept.step [Code C P] {c : C} {env : Env} {y : StrandId} {w : List ObjId} {a a' : Machine P}
    (inv : OtherStep.Inv a) (frame : FrameStep.Inv a) (counted : HandlesCountedIn a)
    (move : stepBy c env a y = some a') (h : Kept y w a) : Kept y w a' := by
  have stepAt' : stepAt c env a (.strand y) = some a' := move
  obtain ⟨m₂, e, raw⟩ := stepBy_next move
  obtain ⟨_, ⟨ta, lookA, _⟩, _⟩ := stepStrand_next_shape raw
  have rel := FrameStep.stepAt_rel frame stepAt'
  refine ⟨fun t' lookB => ?_, fun o ho => ?_⟩
  · have fol := ownStep move lookA lookB
    obtain ⟨wa, holdsA⟩ := h.own ta lookA
    refine ⟨fol.within.trans wa, fun o held => ?_⟩
    rcases fol.holds o held with hx | cnt
    · exact keepHeld inv counted stepAt' (holdsA o hx) (List.mem_of_find?_eq_some lookA) hx
    · exact keepCounted inv stepAt' cnt
  · obtain ⟨al, z, lz, nz, oz⟩ := h.inherited o ho
    have kept : a'.strand? z.id = a.strand? z.id :=
      Classical.byContradiction fun ne => by
        have gone := (rel.strands z.id nz ne).1
        rw [lz] at gone
        cases gone
    exact ⟨keepHeld inv counted stepAt' al (List.mem_of_find?_eq_some lz) (Or.inl oz), z,
      kept.trans lz, nz, oz⟩

/-- Along a member's run alone from its actual launch, the objects it
inherited there stay the same, and each of them and each object it holds or
has begun on lives (`Kept`), also once it has completed. It holds no object
of its own at the launch. -/
theorem keptAlong {Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : Place → Owned → Prop} {m : Machine P}
    (facts : MemberFacts c env J V den T m) (live : m.ended = none) {y : StrandId} {k : MemberKey}
    {start : Machine P} (birth : MemberStart c env m y k start) :
    ∃ t₀ : Strand P, start.strand? y = some t₀ ∧ t₀.holding = [] ∧
      ∀ n, StepsAlone c env.solo y (fun _ => True) start n → Kept y t₀.within n := by
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := id birth
  have toStart : Reaches c env (Machine.start c) start :=
    Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
  obtain ⟨t₀, look₀, done₀, _, mode₀, empty₀⟩ :=
    Birth.bornFree (src := .strand s) reached step mem absent taken
  have point := (Ordinary.onPath facts (Ordinary.advances facts live)).point start ⟨toStart, suffix⟩
  have mem₀ : t₀ ∈ start.strands := List.mem_of_find?_eq_some look₀
  have reach₀ : t₀.reach.holding = t₀.within := by simp [Strand.reach, empty₀]
  have nodup := strandIds_nodup toStart
  have base : Kept y t₀.within start := by
    refine ⟨fun t lt => ?_, fun o' ho => ⟨point.live t₀ mem₀ done₀ o' (by rw [reach₀]; exact ho), ?_⟩⟩
    · obtain rfl := Option.some.inj (look₀.symm.trans lt)
      refine ⟨rfl, fun o' h => ?_⟩
      rcases h with h | h
      · rw [empty₀] at h
        simp at h
      · rw [mode₀] at h
        simp [Mode.begun] at h
    · obtain ⟨r, hr, own⟩ := point.holders t₀ mem₀ done₀ o' (by rw [reach₀]; exact ho)
      refine ⟨r, strand?_of_nodup nodup hr, fun e => ?_, own⟩
      have lr : start.strand? y = some r := by
        rw [← e]
        exact strand?_of_nodup nodup hr
      obtain rfl := Option.some.inj (lr.symm.trans look₀)
      rw [empty₀] at own
      simp at own
  have key : ∀ a, StepsAlone c env.solo y (fun _ => True) start a → Kept y t₀.within a →
      ∀ b, StepsAlone c env.solo y (fun _ => True) a b → Kept y t₀.within b := by
    intro a pre ha b path
    revert pre ha
    induction path with
    | refl => exact fun _ ha => ha
    | step a₁ a₂ b₁ _ move _ ih =>
      intro pre ha
      have sf := ReplaySides.soloFacts facts birth live pre
      exact ih (pre.trans (.step _ _ _ trivial move (.refl _)))
        (Kept.step sf.inv sf.frame sf.counted move ha)
  exact ⟨t₀, look₀, empty₀, key start (.refl _) base⟩

end SoloHeld

open SoloHeld in
/-- #1629. Run alone from its actual launch, a member that has not completed
reaches only live objects through a statement. -/
theorem soloHeldObjectsLive : SoloHeldObjectsLive := by
  intro C P Q _ c env J V den T m facts live y k start birth n solo st look active o held
  obtain ⟨t₀, _, _, kept⟩ := keptAlong facts live birth
  have final := kept n solo
  obtain ⟨wn, holdsN⟩ := final.own st look
  unfold Strand.reach at held
  split at held
  · rw [wn] at held
    exact (final.inherited o held).1
  · exact holdsN o (Or.inl held)

end Kernel
