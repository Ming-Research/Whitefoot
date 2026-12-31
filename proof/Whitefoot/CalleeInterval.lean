module

public import Whitefoot.CalleeDescendants

/-! # From the call row to any point during the invocation -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep FrameReach

variable {c : Started SiteCode} {env : Env} {s y z : StrandId} {a d : ActId}
  {x X : Strand SourcePt} {m n : Machine SourcePt} {ty : SourceTyping}
  {t now : Table} {b : Begun} {E : Env → Prop}

def OnStack (m : Machine SourcePt) (s : StrandId) (d : ActId) : Prop :=
  ∃ x, m.strand? s = some x ∧ d ∈ actsOf x.frames

private theorem ids (st : Strand SourcePt) : actsOf st.frames = (FrameReach.keys st).map (·.1) := by
  simp [actsOf, FrameReach.keys, FrameReach.key, List.map_map, Function.comp_def]

private theorem frameOwned (mem : d ∈ actsOf x.frames) : d ∈ owned x := by
  rw [ids] at mem
  exact List.mem_append_left _ mem

private theorem retained {new gone more} (turn : Turn m x X new gone more)
    (al : Allocated m d) (mem : d ∈ actsOf X.frames) : d ∈ actsOf x.frames := by
  rw [ids] at mem ⊢
  cases turn with
  | same eq _ _ | drop eq _ _ | joined _ eq _ _ _ _ => rwa [eq] at mem
  | push _ _ old eq _ _ fresh _ _ =>
    rw [eq, List.map_append] at mem
    rw [old]
    rcases List.mem_append.mp mem with added | kept
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp added
      exact ((fresh e he).1 al).elim
    · exact kept
  | pop _ _ old eq _ _ _ =>
    rw [eq] at mem
    rw [old, List.map_cons]
    exact List.mem_cons_of_mem _ mem
  | discard _ _ _ eq _ _ => simp [eq] at mem
  | tail _ _ old eq _ fresh _ _ =>
    rw [eq, List.map_cons] at mem
    rw [old, List.map_cons]
    rcases List.mem_cons.mp mem with rfl | kept
    · exact (fresh al).elim
    · exact List.mem_cons_of_mem _ kept
  | link _ _ old eq _ _ _ _ _ =>
    rw [eq] at mem
    rw [old]
    exact mem

theorem OnStack.back {src : StepSource} (onStack : OnStack n s d) (shape : Struct m)
    (step : stepAt c env m src = some n) (al : Allocated m d) (pos : d.2 ≠ 0) :
    OnStack m s d := by
  obtain ⟨X, look, here⟩ := onStack
  have mem : X ∈ n.strands := List.mem_of_find?_eq_some look
  rcases taken shape.inv shape.nd shape.org step with ⟨eq, _⟩ | ⟨x, Z, _, _, _, found, moved, _⟩
  · exact ⟨X, (StrandOrigins.strand?_same eq s).symm.trans look, here⟩
  rcases moved.strands X mem with rfl | ⟨old, _⟩ | born
  · have eq := (found_id look).symm.trans (moved.id.trans (found_id found))
    exact ⟨x, by rw [eq]; exact found, retained moved.turn al here⟩
  · have oldLook := strand?_of_nodup shape.nd old
    rw [found_id look] at oldLook
    exact ⟨X, oldLook, here⟩
  · have own := frameOwned here
    rw [Struct.born_owned (Struct.moved_born moved X born)] at own
    exact (pos (congrArg Prod.snd (List.mem_singleton.mp own))).elim

theorem OnStack.behind (onStack : OnStack m s d) (shape : Struct m) (pos : d.2 ≠ 0)
    (inside : y <+: d.1) (short : a.1.length < d.1.length) : Behind m y a s := by
  obtain ⟨x, look, mem⟩ := onStack
  obtain ⟨g, here, eq⟩ := List.mem_map.mp mem
  have org := shape.org x (List.mem_of_find?_eq_some look) g here
  rw [eq] at org
  refine ⟨1, g, ?_, by rw [eq]; exact pos, org ▸ short, org ▸ inside⟩
  simp only [Machine.frameLine, look]
  exact List.mem_append_left _ here

/-- The invocation is identified by its freshly allocated activation.
Only its presence at the endpoint is required. -/
structure During (m : Machine SourcePt) (y s : StrandId) (a d : ActId)
    (b : Begun) (t : Table) : Prop where
  allocated : Allocated m d
  positive : d.2 ≠ 0
  inside : y <+: d.1
  shorter : a.1.length < d.1.length
  saved : OnStack m s d → t s = some b

theorem During.follow {who : StrandId → Prop} (during : During m y s a d b t)
    (old : Account c E y a m t) (inputs : Inputs c ty) (allow : E env)
    (path : FollowedRuns c env (Machine.beginning? y a) who m t n now) :
    During n y s a d b now := by
  induction path with
  | refl => exact during
  | @host u w pre what path _ step ih =>
    have sh := (old.follow allow path).shape
    exact ⟨allocated_grows sh.inv step ih.allocated, ih.positive, ih.inside, ih.shorter,
      fun onStack => ih.saved (onStack.back sh step ih.allocated ih.positive)⟩
  | @step u w pre z path _ step ih =>
    have account := old.follow allow path
    have move : stepAt c env u (.strand z) = some w := step
    refine ⟨allocated_grows account.shape.inv move ih.allocated, ih.positive, ih.inside,
      ih.shorter, ?_⟩
    intro onStack
    have prev := onStack.back account.shape move ih.allocated ih.positive
    have hit := ih.saved prev
    by_cases same : s = z
    · subst z
      have behind := prev.behind account.shape ih.positive ih.inside ih.shorter
      obtain ⟨_, _, raw⟩ := stepBy_next step
      obtain ⟨_, ⟨st, look, live⟩, _⟩ := stepStrand_next_shape raw
      have no := behind.noRow account.shape ((account.ready inputs).2 (Future.refl u)) look live
      simp [stillExecuting, no, hit]
    · obtain ⟨x, look, _⟩ := prev
      simp [stillExecuting, same, look, hit]


/-- A physical call, read in an outer body, installs the body's row on
the executing strand. The fresh callee starts at this very step. -/
theorem During.call {h : Frame SourcePt} {fs : Frames} {store evs p args ds q}
    (old : Account c E y a m t) (inputs : Inputs c ty)
    (step : stepBy c env m s = some n) (look : m.strand? s = some x)
    (ran : StepUses.Ran c m x h fs store evs (.call p args ds q))
    (read : h.readAct = a) (inside : y <+: h.origin)
    (short : a.1.length < h.origin.length) (present : ∃ g ∈ m.memberLine y s, g.act = a) :
    let callee := (h.origin, (m.counts h.origin).acts)
    OnStack n s callee ∧ During n y s a callee ⟨h.point, m, s⟩
      (stillExecuting t ((m.beginning? y a s).or (t s)) m s) := by
  have head : rowFrame? m (.strand s) = some h := by
    simp [rowFrame?, look, ran.owes, ran.mode, ran.frames]
  have row := reading_selected old.shape ((old.ready inputs).2 (Future.refl m))
    step head read inside present
  have hit : m.beginning? y a s = some ⟨h.point, m, s⟩ :=
    beginning_iff.mpr ⟨_, head, row, rfl⟩
  obtain ⟨u, eff, ok, done⟩ := ReplaySteps.rowNextOfPlain step look ran.owes ran.mode ran.frames ran.row rfl
  have out : OnStack n s (h.origin, (m.counts h.origin).acts) := by
    have pre := (StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands m x.id store evs) s).trans look
    have id := found_id look
    have set : ∀ {Z : Strand SourcePt}, u.strands =
        Strands.setL (ReplaySteps.rowMachine m x.id store evs).strands Z → Z.id = s →
        u.strand? s = some Z := fun sh eq => ReplaySteps.found pre eq sh
    rw [done]
    refine ⟨_, set (Strands.call_strands ok) id, ?_⟩
    rw [actsOf, List.map_cons, List.mem_cons]
    left
    simp [ReplaySteps.rowMachine_counts]
  have al : Allocated n (h.origin, (m.counts h.origin).acts) := by
    obtain ⟨st, found, mem⟩ := out
    have shape := structural old.shape (src := .strand s) (env := env) step
    apply shape.allocated (List.mem_of_find?_eq_some found)
    exact frameOwned mem
  refine ⟨out, al, Nat.ne_of_gt (old.shape.inv.first _), inside, short, fun _ => ?_⟩
  simp [stillExecuting, hit]

/-- The table entry on a live descendant is that of the strand carrying
the invocation. The intervening frames can include further taken sites. -/
theorem During.descendant (during : During m y s a d b t) (shape : Struct m)
    (ok : Aligned m.members c m) (carry : Inherited m y a t)
    (look : m.strand? z = some x) (live : x.completed = false)
    {fuel : Nat} {g : Frame SourcePt} (mem : g ∈ m.frameLine fuel z) (act : g.act = d)
    (home : OnStack m s d) : t z = some b := by
  induction fuel generalizing z x with
  | zero => simp [Machine.frameLine] at mem
  | succ k ih =>
    simp only [Machine.frameLine, look] at mem
    rcases List.mem_append.mp mem with localFrame | parent
    · obtain ⟨st, found, frames⟩ := home
      have left : d ∈ owned x := frameOwned (x := x) (List.mem_map.mpr ⟨g, localFrame, act⟩)
      have right := frameOwned frames
      have eq := (shape.apart x (List.mem_of_find?_eq_some look) st
        (List.mem_of_find?_eq_some found) d left).1 d right rfl
      rw [found_id look, found_id found] at eq
      rw [eq]
      exact during.saved ⟨st, found, frames⟩
    · split at parent
      · rename_i member
        obtain ⟨_, waits, _⟩ := ok _ _ look
        obtain ⟨_, _, _, _, _, _, _, found, active, _⟩ := waits.2 member live
        have org := line_origin shape parent
        rw [act] at org
        have behind : Behind m y a x.starter := ⟨k, g, parent,
          by rw [act]; exact during.positive, org ▸ during.shorter, org ▸ during.inside⟩
        have eq := carry x (List.mem_of_find?_eq_some look) member live behind
        rw [found_id look] at eq
        exact eq.trans (ih found active parent)
      · cases parent

/-- Carry a call across the switch to isolated execution, retaining the
inheritance relation needed for a live descendant on another strand. -/
theorem During.alone {solo : StrandId} (during : During m y s a d b t)
    (inputs : Inputs c ty)
    (pre : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
      (Machine.start c) (fun _ => none) m t)
    (path : FollowedRuns c env.solo (Machine.beginning? y a) (· = solo) m t n now) :
    During n y s a d b now ∧ Inherited n y a now :=
  ⟨during.follow (E := fun e => e = env ∨ e = env.solo)
    (Account.initial.follow (.inl rfl) pre) inputs (.inr rfl) path,
    inheritedAlone inputs pre path⟩

#print axioms During.alone
#print axioms During.call
#print axioms During.follow
#print axioms During.descendant

end Kernel.CalleeRows
