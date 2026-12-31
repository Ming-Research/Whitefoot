module

public import Whitefoot.DescribeProof.MemberDepth
public import Whitefoot.DescribeProof.MemberLaunchTargets
public import Whitefoot.DescribeProof.MemberRunLower

/-!
# An activation keeps its member role

A frame that goes on stays in the member it is of, or in none, also while it
waits below others. Follow this back through a step: a frame found with a
role in the new machine had it in the old one, if its activation existed.
A frame that a step puts below others that it starts is a member.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberRoles

open ReadyArrivalsProof MemberStacks RowReasons SourceJoins

abbrev Role := ActId × Option (String × SPos × ActId)

def role (f : Frame SourcePt) : Role := (f.act, f.point.memberOf)

/-- The roles on a stack. The running frame of a strand that waits is read
at the point it goes on at. -/
def roles (mode : Mode SourcePt) (fs : List (Frame SourcePt)) : List Role :=
  match mode with
  | .run => fs.map role
  | .joining _ _ q | .host _ _ _ q _ | .atomic _ _ _ q =>
    match fs with
    | [] => []
    | f :: rest => (f.act, q.memberOf) :: rest.map role

theorem roleActs (x : Strand SourcePt) : (roles x.mode x.frames).map Prod.fst = stackActs x := by
  cases x.mode <;> cases h : x.frames <;>
    simp [roles, stackActs, FrameReach.keys, h, List.map_map, Function.comp_def, role, FrameReach.key]

/-- What a row's control does with the role `r` of the frame that ran it. -/
def follows (r : Option (String × SPos × ActId)) : Control SourcePt → Prop
  | .tail q _ _ => r = none ∧ q.memberOf = none
  | .ret _ | .endExecution .. => True
  | .overlap ms _ q => q.memberOf = r ∧ ∀ e ∈ ms, e.1.memberOf ≠ none
  | .goto q | .call _ _ _ q | .start _ _ _ q _ | .join q | .joinOne _ q
  | .create _ _ _ _ q | .share _ _ q | .close _ _ q
  | .scopeExit _ _ q | .atomicBegin _ _ q | .atomicEnd q | .host _ _ _ _ _ q
  | .input _ q => q.memberOf = r

variable {b : Started SiteCode} {env : Env} {m n : Machine SourcePt} {s : StrandId}
  {x y : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {e : List Effect} {ctl : Control SourcePt}

theorem siteUncalled {c : SiteCode} {pt : SourcePt} {site_ : SourceSite} (site : c.siteAt pt = some site_) :
    pt.callAct? = none := by
  cases called : pt.callAct? with
  | none => rfl
  | some a =>
    obtain ⟨fn, pos, phase, who⟩ := pt
    have who_ : who = some (.call a) := called_role called
    subst who_
    have none_ := SiteCode.no_launch c fn pos phase a
    rw [none_] at site
    cases site

private theorem atSite {site_ : SourceSite} (site : b.code.siteAt f.point = some site_) :
    RowFinishes (follows f.point.memberOf) (b.code.rowAt f.point f.act) := by
  have uncalled := siteUncalled site
  have back : ∀ q : SourcePt, q.caller = none → (backTo f.point.inside q).memberOf = f.point.memberOf := by
    intro q plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    rw [memberOf_uncalled called, memberOf_uncalled uncalled, inside]
  simp only [SiteCode.rowAt, site]
  unfold siteRow
  split
  · exact .outside _
  split
  · split
    rotate_left
    · refine readRefs_finishes (Q := follows f.point.memberOf)
        (k := fun refs => .finish (.goto {f.point with caller := some (.launch none refs f.point.inside)}))
        _ (fun refs => .finish _ ?_) _ _
      show SourcePt.memberOf _ = f.point.memberOf
      rw [memberOf_uncalled uncalled]
      exact memberOf_uncalled (pt := { f.point with caller := some (.launch none refs f.point.inside) }) rfl
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ ⟨back _ rfl, fun e he => ?_⟩
    obtain ⟨pos, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    rw [(member_begins made).1]
    exact Option.some_ne_none _
  · split
    · refine .finish _ ⟨back _ rfl, fun e he => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      show SourcePt.memberOf (MemberAt.next _ _) ≠ none
      rw [memberOf_next]
      exact Option.some_ne_none _
    · exact .outside _

private theorem rowFollows (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (good : b.code.Good f.point) {t : Store} {events : List RowEvent}
    (row : execRow x.reach (Code.rowAt b f.point f.act) m.store [] = .ok t events ctl) :
    follows f.point.memberOf ctl := by
  cases site : b.code.siteAt f.point with
  | some site_ => exact own_execRow_finishes x.reach (atSite (b := b) (f := f) site) row
  | none =>
    obtain ⟨ty, accepts, texts, once⟩ := ok
    have settled := (settle.rows f.point f.act good).exec row
    have leads := nonSiteRoles accepts texts once good site row settled
    cases ctl
    case tail entry args rel =>
      refine ⟨?_, leads⟩
      have uncalled : f.point.callAct? = none := by
        cases called : f.point.callAct? with
        | none => rfl
        | some a =>
          rcases call_row accepts texts once good (called_role called) row with eq | ⟨_, _, _, eq, _⟩ <;> cases eq
      rw [memberOf_uncalled uncalled]
      cases inside : f.point.inside with
      | none => rfl
      | some w =>
        have goes := Loop.keepsInside (m := m) (x := x) good.placed row w inside
        cases goes.1
    case call | start => exact leads.2
    case atomicBegin => exact leads.2
    case overlap | close | input => exact leads.elim
    all_goals first | exact True.intro | exact leads

/-- What one step does to the roles on a stack. A step that puts frames on a
stack leaves the running one's role as it was, and all but the first of the
new frames are members. -/
inductive Move : List Role → List Role → Prop
  | same (xs) : Move xs xs
  | pop (a xs) : Move (a :: xs) xs
  | push (a b : Role) (xs pre : List Role) (keep : b = a) (low : ∀ t ∈ pre.tail, t.2 ≠ none) :
      Move (a :: xs) (pre ++ b :: xs)
  | tail (a b : Role) (xs : List Role) (was : a.2 = none) (now : b.2 = none) : Move (a :: xs) (b :: xs)

private theorem emitEnd (u : Machine SourcePt) (id : StrandId) (ks : List EvKind) :
    (u.emit id ks).ended = u.ended := by unfold Machine.emit; split <;> rfl

private def Changes (before : List Role) (id : StrandId) (u : Machine SourcePt) :=
  u.ended.isSome = true ∨ ∃ M z, u = Machine.setStrand M z ∧ z.id = id ∧ Move before (roles z.mode z.frames)

private theorem orderedPoint (o : StrandId) : ∀ (es : List (SourcePt × List (String × Held))) (d : Nat),
    ∀ g ∈ ReplayEffects.orderedFrames o d es, ∃ e ∈ es, g.point = e.1
  | [], _, _, h => by cases h
  | (entry, args) :: rest, d, g, h => by
    rcases List.mem_cons.mp h with rfl | more
    · exact ⟨(entry, args), List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, eq⟩ := orderedPoint o rest (d + 1) g more
      exact ⟨e, List.mem_cons_of_mem _ he, eq⟩

private theorem rowMove {accs : List Access} {eff : List Effect}
    (mode : x.mode = .run) (frames : x.frames = f :: fs) (keep : follows f.point.memberOf ctl)
    (h : applyControl env m x f fs ctl accs eff = .next n e) :
    Changes (role f :: fs.map role) x.id n := by
  cases ctl
  case tail =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine .inr ⟨_, _, rfl, rfl, ?_⟩
         simp only [mode, roles, List.map_cons]
         exact .tail _ _ _ keep.1 keep.2)
  case overlap ms cells q =>
    have low : ∀ (o : StrandId) (d : Nat), ∀ t ∈ ((ReplayEffects.orderedFrames o d ms).map role).tail,
        t.2 ≠ none := by
      intro o d t ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail ht)
      obtain ⟨e, he, eq⟩ := orderedPoint o ms d g hg
      show g.point.memberOf ≠ none
      rw [eq]
      exact keep.2 e he
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine .inr ⟨_, _, rfl, rfl, ?_⟩
         simp only [mode, frames, roles, List.map_append, List.map_cons, ReplayEffects.inOrder_frames]
         first
           | exact .push _ _ _ [] (congrArg (Prod.mk f.act) keep.1) (fun _ ht => absurd ht List.not_mem_nil)
           | exact .push _ _ _ _ (congrArg (Prod.mk f.act) keep.1) (low _ _))
  all_goals
    simp only [applyControl] at h
    repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; left; rw [emitEnd]; rfl)
    | (cases h; left; show (Machine.emit _ _ _).ended.isSome = true; rw [emitEnd]; rfl)
    | (cases h
       refine .inr ⟨_, _, rfl, rfl, ?_⟩
       simp only [mode, frames, roles, List.map_cons, List.map_nil]
       first
         | exact .pop _ _
         | exact .push _ _ _ [] (congrArg (Prod.mk f.act) keep) (fun _ ht => absurd ht List.not_mem_nil)
         | exact .push _ _ _ [_] (congrArg (Prod.mk f.act) keep) (fun _ ht => absurd ht List.not_mem_nil))

private theorem resumeMove {z : Strand SourcePt} {q : SourcePt} {u : Machine SourcePt} (mode : z.mode = .run) :
    Changes (roles (.joining [] [] q) z.frames) z.id (u.setStrand (z.goto q)) := by
  refine .inr ⟨_, _, rfl, ?_, ?_⟩
  · unfold Strand.goto
    split <;> rfl
  · unfold Strand.goto
    cases fr : z.frames <;> simp only [mode, roles, fr, List.map_nil, List.map_cons, role] <;> exact .same _

private theorem strandMove (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (look : m.strand? s = some x)
    (h : stepStrand b env m s = .next n e) : Changes (roles x.mode x.frames) x.id n := by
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
          exact rowMove (x := { Launch.tick x' with mode := .run, completed := false, pending := [] }) rfl fr
            (rowFollows (b := b) (f := g) (m := m) (x := x') settle ok good row) h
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

theorem stepMove {src : StepSource} (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some n)
    (live : n.ended = none) (get : m.strand? s = some x) (found : n.strand? s = some y) :
    Move (roles x.mode x.frames) (roles y.mode y.frames) := by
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
        rcases strandMove settle ok reach get raw with done | ⟨M, z, rfl, id_, kept⟩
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
    · rw [StrandSteps.otherKeeps reach step get same] at found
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
    · rw [StrandSteps.otherKeeps reach step get same] at found
      cases found
      exact .same _

/-! ## Back through a step -/

variable {u v : Machine SourcePt} {src : StepSource} {a : Role} {tail : List Role}

private theorem previous {xs ys : List Role} (move : Move xs ys) (sub : a :: tail <:+ ys)
    (acts : (a :: tail).map Prod.fst <:+ xs.map Prod.fst) : a ∈ xs := by
  have deep : tail.length < xs.length := by
    have le := acts.length_le
    simp only [List.length_map, List.length_cons] at le
    exact le
  cases move with
  | same => exact sub.subset List.mem_cons_self
  | pop => exact List.mem_cons_of_mem _ (sub.subset List.mem_cons_self)
  | push z t rest pre keep _ =>
    subst t
    exact (List.suffix_of_suffix_length_le sub (List.suffix_append _ _) deep).subset List.mem_cons_self
  | tail z t rest was now =>
    rcases List.suffix_cons_iff.mp sub with eq | lower
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have whole := acts.eq_of_length (by simp)
      simp only [List.map_cons, List.cons.injEq] at whole
      have top : a = z := Prod.ext whole.1 (now.trans was.symm)
      rw [top]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lower.subset List.mem_cons_self)

private theorem follow (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (hy : y ∈ u.strands) : u.strand? y.id = some y :=
  strand?_of_nodup (FrameReach.struct_reaches (reach.tail step)).nd hy

theorem priorRole (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (live : u.ended = none) (hy : y ∈ u.strands) (ha : a ∈ roles y.mode y.frames)
    (old : FrameStep.Allocated m a.1) : ∃ x ∈ m.strands, x.id = y.id ∧ a ∈ roles x.mode x.frames := by
  obtain ⟨pre, rest, eq⟩ := List.append_of_mem ha
  have sub : a :: rest <:+ roles y.mode y.frames := ⟨pre, eq.symm⟩
  have acts := sub.map Prod.fst
  rw [roleActs, List.map_cons] at acts
  obtain ⟨x, hx, id, prior⟩ := stackBefore reach step old hy acts
  have look : m.strand? y.id = some x := by
    rw [← id]
    exact strand?_of_nodup (FrameReach.struct_reaches reach).nd hx
  refine ⟨x, hx, id, previous (stepMove settle ok reach step live look (follow reach step hy)) sub ?_⟩
  rw [roleActs, List.map_cons]
  exact prior

theorem earlierRole (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (path : Reaches b env m u)
    (live : u.ended = none) (hy : y ∈ u.strands) (ha : a ∈ roles y.mode y.frames)
    (old : FrameStep.Allocated m a.1) : ∃ x ∈ m.strands, x.id = y.id ∧ a ∈ roles x.mode x.frames := by
  induction path with
  | refl => exact ⟨y, hy, rfl, ha⟩
  | step m v t from_ step rest ih =>
    obtain ⟨z, hz, same, mem⟩ := ih (reach.tail step) live hy ha
      (FrameStep.allocated_grows (FrameReach.struct_reaches reach).inv step old)
    have running : v.ended = none := by
      cases rest with
      | refl => exact live
      | step _ _ _ _ next => exact running_of_stepAt next
    obtain ⟨x, hx, id, prior⟩ := priorRole settle ok reach step running hz mem old
    exact ⟨x, hx, id.trans same, prior⟩

/-- An activation that a step both begins and leaves waiting is a member. -/
theorem waitingMember (settle : RowsSettle b b.code.Good) (ok : Loop.PlainRows b.code)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (live : u.ended = none) (hy : y ∈ u.strands) (ha : a ∈ (roles y.mode y.frames).tail)
    (new : ¬ FrameStep.Allocated m a.1) : a.2 ≠ none := by
  have inv := FrameReach.struct_reaches reach
  have known : ∀ x ∈ m.strands, a ∉ roles x.mode x.frames := by
    intro x hx mem
    have act := List.mem_map_of_mem (f := Prod.fst) mem
    rw [roleActs] at act
    exact new (inv.allocated hx (List.mem_append_left _ act))
  cases look : m.strand? y.id with
  | none =>
    -- A strand that the step started has its first activation alone.
    intro _
    rcases FrameReach.taken inv.inv inv.nd inv.org step with ⟨eq, _⟩ | ⟨x, X, _, gone, B, found, moved, _⟩
    · rw [strand?_of_nodup inv.nd (eq ▸ hy)] at look
      cases look
    rcases moved.strands y hy with eq | ⟨prior, _⟩ | born
    · subst X
      rw [moved.id, Lineage.foundId found, found] at look
      cases look
    · rw [strand?_of_nodup inv.nd prior] at look
      cases look
    · have fresh := FrameReach.Struct.moved_born moved y born
      have shape := roleActs y
      rw [stackActs, fresh.keys] at shape
      have one := congrArg List.length shape
      simp only [List.length_map, List.length_cons, List.length_nil] at one
      cases rs : roles y.mode y.frames with
      | nil => rw [rs] at ha; cases ha
      | cons r rest =>
        rw [rs] at ha one
        cases rest with
        | nil => cases ha
        | cons => simp at one
  | some x =>
    have old := known x (List.mem_of_find?_eq_some look)
    have move := stepMove settle ok reach step live look (follow reach step hy)
    revert ha old move
    generalize roles x.mode x.frames = xs
    generalize roles y.mode y.frames = ys
    intro ha old move
    cases move with
    | same => exact absurd (List.mem_of_mem_tail ha) old
    | pop => exact absurd (List.mem_cons_of_mem _ (List.mem_of_mem_tail ha)) old
    | tail => exact absurd (List.mem_cons_of_mem _ ha) old
    | push z t rest pre keep low =>
      subst t
      cases pre with
      | nil => exact absurd (List.mem_cons_of_mem _ ha) old
      | cons first more =>
        rcases List.mem_append.mp ha with added | under
        · exact low a added
        · exact absurd under old

/-- An activation has one role in a machine. -/
theorem oneRole (inv : FrameReach.Struct m) (hx : x ∈ m.strands) (hy : y ∈ m.strands) {d : ActId}
    {p q : Option (String × SPos × ActId)} (left : (d, p) ∈ roles x.mode x.frames)
    (right : (d, q) ∈ roles y.mode y.frames) : p = q := by
  have la : d ∈ stackActs x := by rw [← roleActs]; exact List.mem_map_of_mem (f := Prod.fst) left
  have ra : d ∈ stackActs y := by rw [← roleActs]; exact List.mem_map_of_mem (f := Prod.fst) right
  have id := (inv.apart x hx y hy d (List.mem_append_left _ la)).1 _ (List.mem_append_left _ ra) rfl
  cases SerialSites.nodup_inj inv.nd x hx y hy id
  have nd : ((roles x.mode x.frames).map Prod.fst).Nodup := by
    rw [roleActs]
    exact (List.nodup_append.mp (inv.once x hx)).1
  exact congrArg Prod.snd (SerialSites.nodup_inj nd _ left _ right rfl)

theorem readyRole {k : Frame SourcePt} (ready : Kernel.Ready m s k) :
    ∃ x ∈ m.strands, x.id = s ∧ MemberRoles.role k ∈ roles x.mode x.frames := by
  obtain ⟨_, x, look, _, _, mode, _, head⟩ := ready
  refine ⟨x, List.mem_of_find?_eq_some look, Lineage.foundId look, ?_⟩
  rw [mode, head]
  exact List.mem_cons_self

#print axioms priorRole
#print axioms earlierRole
#print axioms waitingMember
#print axioms oneRole

end Kernel.DescribeProof.MemberRoles
