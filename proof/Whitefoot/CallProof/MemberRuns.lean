module

public import Whitefoot.CallProof.CallWritten
public import Whitefoot.CallProof.RowCovered
public import Whitefoot.CalleeReady
public import Whitefoot.DescribeProof.FrameLevels

/-!
# The frame that runs a member's access [EFF-2, WAIT-2]

An access that a member of a function's own body makes, or an activation begun
from the member, at a place the function was passed, belongs to one frame that
the execution determines (`member_runs`): the frame at a call that led to it,
or the activation's own running frame, the frame whose control named a place
that a result goes to, or the last to run before a guard took effect. While
such a frame runs the function still has its own (`within_has`), so the
parameter that the frame's statement names is there to read. What a join
combines has no frame of a statement.

What the source reading owes is that the node of that frame contributes a path
over the access (`MemberNodesCover`).
-/

@[expose] public section


namespace Kernel.CallProof

open Joins RowComparison StrandLocal

/-! ## A launching frame stays under what it launched -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat} {s : StrandId} {A B : ActId}

omit [Code C P] in
theorem at_has {m : Machine P} {k : Nat} (h : FrameReach.At m s k A) : m.hasFrame A := by
  obtain ⟨x, ks, _, look, suf, _, _⟩ := h
  exact ⟨x, List.mem_of_find?_eq_some look,
    mem_framed.mp (List.mem_map.mpr ⟨(A, ks), suf.subset List.mem_cons_self, rfl⟩)⟩

/-- As long as an activation has a frame, the frame keeps its level, and so does
each below it. -/
theorem level_between (run : RunTo c env ms p) {e n k : Nat} (le : e ≤ n) (upto : n ≤ p)
    (at_ : FrameReach.At (ms e) s k B) (last : (ms n).hasFrame B) :
    FrameReach.At (ms n) s k B ∧ ∀ i a, i < k → FrameReach.At (ms e) s i a → FrameReach.At (ms n) s i a := by
  induction le with
  | refl => exact ⟨at_, fun _ _ _ h => h⟩
  | @step n le ih =>
    have early : n ≤ p := Nat.le_of_succ_le upto
    have before := frame_between run (show e ≤ n from le) (Nat.le_succ n) upto (at_has at_) last
    obtain ⟨there, lower⟩ := ih early before
    obtain ⟨src, step⟩ := run.2 n upto
    have reach := run.started early
    exact ⟨DescribeProof.FrameLevels.level_step reach step there last,
      fun i a lt h => FrameReach.stays_one reach step lt there.deep (lower i a lt h)⟩

/-- A step that transfers to no other activation puts what it begins above the
running frame, or on a strand of its own. -/
theorem begun_level (run : RunTo c env ms p) {j : Nat} (lt : j < p) {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) B)
    (stays : ∀ entry args rel, ¬ RowAt c env (ms j) s st g (.tail entry args rel)) :
    (∃ k i, i < k ∧ FrameReach.At (ms (j + 1)) s k B ∧ FrameReach.At (ms (j + 1)) s i g.act) ∨
      ∃ w, B = (w, 0) ∧ FrameReach.At (ms (j + 1)) w 0 B := by
  have reach := run.started (Nat.le_of_lt lt)
  have after := run.started (show j + 1 ≤ p from lt)
  have step : stepAt c env (ms j) (.strand s) = some (ms (j + 1)) := begins.step
  have W := FrameReach.struct_reaches reach
  have nd := (FrameReach.struct_reaches after).nd
  obtain ⟨no, _⟩ := begun_fresh begins
  obtain ⟨_, _, look, _, _, rest, frames⟩ := begins.running
  have mem := List.mem_of_find?_eq_some look
  obtain ⟨y, hy, h, hh, act⟩ := begins.begun
  have here : B ∈ framed y := mem_framed.mpr ⟨h, hh, act⟩
  have old : y ∈ (ms j).strands → False := fun was => no (frame_allocated reach was here)
  have out : B ∈ framed st → False := fun was => no (frame_allocated reach mem was)
  rcases FrameReach.taken W.inv W.nd W.org step with ⟨same, _⟩ | ⟨x, X, new, gone, born, look', moved, _⟩
  · rw [same] at hy
    exact (old hy).elim
  obtain rfl : x = st := Option.some.inj ((show (ms j).strand? s = some x from look').symm.trans look)
  rcases moved.strands y hy with same | ⟨was, _⟩ | isBorn
  · subst same
    have found : (ms (j + 1)).strand? s = some y := by
      have f := strand?_of_nodup nd hy
      rw [moved.id, Lineage.foundId look] at f
      exact f
    have kept : g.act ∈ framed y := by
      rcases step_turn reach step with keep | ⟨z, look₂, keep | ⟨Z, id_, _, _, turn, all⟩⟩
      · exact (old (keep y hy)).elim
      · exact (old (keep y hy)).elim
      obtain rfl : z = x := Option.some.inj ((show (ms j).strand? s = some z from look₂).symm.trans look)
      rcases all y hy with same | ⟨was, _⟩ | ⟨fresh, _⟩
      · subst same
        rcases turn with ⟨f, fs, store, evs, ctl, ran, turn⟩ | late
        · have row : RowAt c env (ms j) s z f ctl := ran_row reach step look ran
          obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
          have R := turn.frames
          generalize e : y.frames = L at R
          cases R with
          | goes pt kids _ => exact mem_framed.mpr ⟨{ f with point := pt, children := kids }, by rw [e]; exact List.mem_cons_self, rfl⟩
          | called new pt _ _ _ _ =>
            exact mem_framed.mpr
              ⟨{ f with point := pt }, by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          | members gs pt _ _ =>
            exact mem_framed.mpr
              ⟨{ f with point := pt }, by rw [e]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩
          | returned _ =>
            exact (out (mem_framed.mpr ⟨h, by rw [frames]; exact List.mem_cons_of_mem _ (e ▸ hh), act⟩)).elim
          | replaced new _ _ _ is =>
            obtain ⟨_, _, _, rfl⟩ := is
            exact (stays _ _ _ row).elim
        · rcases late.frames with same | ⟨f, fs, pt, was, now⟩
          · exact (out (mem_framed.mpr ⟨h, same ▸ hh, act⟩)).elim
          · rw [now] at hh
            rcases List.mem_cons.mp hh with rfl | hh
            · exact (out (mem_framed.mpr ⟨f, by rw [was]; exact List.mem_cons_self, act⟩)).elim
            · exact (out (mem_framed.mpr ⟨h, by rw [was]; exact List.mem_cons_of_mem _ hh, act⟩)).elim
      · exact (old was).elim
      · have known := (FrameReach.struct_reaches reach).inv.ids z mem
        rw [Lineage.foundId look] at known
        rw [Lineage.foundId found] at fresh
        exact (fresh known).elim
    have keyed : FrameReach.keys x = (g.act, g.children) :: rest.map FrameReach.key := by
      unfold FrameReach.keys
      rw [frames]
      rfl
    have same : FrameReach.keys y = FrameReach.keys x → False := fun hk => out (by
      unfold framed at here ⊢
      rw [← hk]
      exact here)
    cases moved.turn with
    | same hk _ _ => exact (same hk).elim
    | drop hk _ _ => exact (same hk).elim
    | joined _ hk _ _ _ _ => exact (same hk).elim
    | @push a ks L N _ _ hk hK _ _ _ owes _ =>
      obtain ⟨top, _⟩ := Prod.mk.inj (List.cons.inj (keyed.symm.trans hk)).1
      have sits : B ∈ N.map (·.1) := by
        unfold framed at here
        rw [hK, List.map_append] at here
        rcases List.mem_append.mp here with above | below
        · exact above
        · exact (out (by unfold framed; rw [hk]; exact below)).elim
      obtain ⟨⟨b, kb⟩, inN, is⟩ := List.mem_map.mp sits
      obtain rfl : b = B := is
      obtain ⟨N₁, N₂, rfl⟩ := List.append_of_mem inN
      refine .inl ⟨(N₂ ++ (a, ks) :: L).length, L.length, by simp only [List.length_append, List.length_cons]; omega,
        ⟨y, kb, N₂ ++ (a, ks) :: L, found, ⟨N₁, by rw [hK]; simp⟩, rfl, fun _ => by rw [owes]; rfl⟩,
        ⟨y, ks, L, found, ⟨N₁ ++ (b, kb) :: N₂, by rw [hK, top]⟩, rfl, fun _ => by rw [owes]; rfl⟩⟩
    | pop _ _ hk hK _ _ _ =>
      refine (out ?_).elim
      unfold framed at here ⊢
      rw [hk]
      rw [hK] at here
      exact List.mem_cons_of_mem _ here
    | discard _ _ _ hK _ _ =>
      unfold framed at here
      rw [hK] at here
      cases here
    | @tail a b L _ _ hk hK _ fresh _ _ =>
      obtain ⟨top, _⟩ := Prod.mk.inj (List.cons.inj (keyed.symm.trans hk)).1
      have apart := DescribeProof.running_apart W mem hk
      unfold framed at kept
      rw [hK, top] at kept
      rcases List.mem_cons.mp kept with eq | below
      · refine (fresh ?_).elim
        rw [← (show a = b from eq), ← top]
        exact running_allocated begins.running
      · exact (apart below).elim
    | link _ _ hk hK _ _ _ _ _ _ =>
      refine (out ?_).elim
      unfold framed at here ⊢
      rw [hk]
      rw [hK] at here
      exact here
  · exact (old was).elim
  · have bn := FrameReach.Struct.moved_born moved y isBorn
    have only : framed y = [(y.id, 0)] := by
      unfold framed
      rw [bn.keys]
      rfl
    rw [only] at here
    obtain rfl := List.mem_singleton.mp here
    exact .inr ⟨y.id, rfl, y, [], [], strand?_of_nodup nd hy, by rw [bn.keys]; exact List.suffix_refl _, rfl,
      fun _ => by rw [bn.pending]; rfl⟩

/-- While an activation has a frame, so has the one that launched it. -/
theorem launcher_has (run : RunTo c env ms p) {j n : Nat} (lt : j < p) {st : Strand P} {g : Frame P}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) B)
    (stays : ∀ entry args rel, ¬ RowAt c env (ms j) s st g (.tail entry args rel)) (less : j < n) (upto : n ≤ p)
    (last : (ms n).hasFrame B) : (ms n).hasFrame g.act := by
  rcases begun_level run lt begins stays with ⟨k, i, ik, top, low⟩ | ⟨w, rfl, first⟩
  · exact at_has ((level_between run less upto top last).2 i _ ik low)
  · obtain ⟨y, ks, L, look, suf, _, _⟩ := (level_between run less upto first last).1
    have id : y.id = w := Lineage.foundId look
    have frames : y.frames ≠ [] := by
      intro none_
      have empty : FrameReach.keys y = [] := by
        unfold FrameReach.keys
        rw [none_]
        rfl
      rw [empty] at suf
      cases List.suffix_nil.mp suf
    obtain ⟨j', s', st', g', k', lt', begins', kid⟩ :=
      (placed run n upto y (List.mem_of_find?_eq_some look)).born (by rw [id]; exact started_ne_root begins) frames
    rw [id] at begins'
    obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins' (Nat.lt_of_lt_of_le lt' upto)
    exact at_has kid.at

/-- A frame that is ready to run a row runs it in this step, or is still ready
after it. -/
theorem ready_steps (run : RunTo c env ms p) {q : Nat} (lt : q < p) (going : (ms (q + 1)).ended = none) {st : Strand P}
    {fr : Frame P} (frame : RunningFrame c env (ms q) s st fr) :
    stepBy c env (ms q) s = some (ms (q + 1)) ∨ RunningFrame c env (ms (q + 1)) s st fr := by
  obtain ⟨reach, _, look, owes, mode, rest, frames⟩ := frame
  obtain ⟨src, step⟩ := run.2 q lt
  have live : src ≠ .terminate := by
    rintro rfl
    have over := ReadyArrivalsProof.terminate_ended step
    rw [going] at over
    cases over
  by_cases own : src.concerns = s
  · exact .inl (by_strand step own live look (by rw [mode]; exact fun h => h))
  · refine .inr ⟨reach.tail step, going, ?_, owes, mode, rest, frames⟩
    refine Eq.trans (Classical.byContradiction fun changed => ?_) look
    have none_ := ((frameRecords _ _ c env _ _ src reach step).1 s (Ne.symm own) changed).1
    rw [look] at none_
    cases none_

end

/-- The last turn before `t` at which `Q` holds. -/
theorem last_before {Q : Nat → Prop} : ∀ t : Nat, (∃ q < t, Q q) → ∃ q < t, Q q ∧ ∀ u, q < u → u < t → ¬ Q u
  | 0, ⟨_, lt, _⟩ => absurd lt (Nat.not_lt_zero _)
  | t + 1, ⟨q, lt, h⟩ => by
    by_cases now : Q t
    · exact ⟨t, Nat.lt_succ_self t, now, fun u gt less => by omega⟩
    · have less : q < t := by
        rcases Nat.lt_or_ge q t with less | ge
        · exact less
        · obtain rfl : q = t := by omega
          exact (now h).elim
      obtain ⟨q', lt', h', last⟩ := last_before t ⟨q, less, h⟩
      refine ⟨q', Nat.lt_succ_of_lt lt', h', fun u gt less' => ?_⟩
      rcases Nat.lt_or_ge u t with before | ge
      · exact last u gt before
      · obtain rfl : u = t := by omega
        exact now

/-! ## The members of a function's own body -/

section
variable {T K C P : Type} {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

theorem _root_.Kernel.RunsWithin.begun [Code C P] {A B : ActId} (h : RunsWithin c env prog r ms p A B) : BegunFrom c env ms p A B := by
  induction h with
  | self => exact .self
  | member _ begins lt _ _ ih => exact .step ih begins lt

theorem _root_.Kernel.RunsWithin.trans [Code C P] {A B D : ActId} (h : RunsWithin c env prog r ms p A B)
    (k : RunsWithin c env prog r ms p B D) : RunsWithin c env prog r ms p A D := by
  induction k with
  | self => exact h
  | member _ begins lt at_ node ih => exact .member ih begins lt at_ node

/-- A row at a node that calls nothing names no place for a result and
transfers to no activation. -/
theorem quiet_control [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] (laid : Laid prog c r) {m : Machine P}
    {s : StrandId} {st : Strand P} {fr : Frame P} {ctl : Control P} (row : RowAt c env m s st fr ctl) {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b) (reached : i ∈ reachableVertices b)
    (node : (b.node i).callSite? = none) : ctl.callWrites = [] ∧ ∀ entry args rel, ctl ≠ .tail entry args rel := by
  obtain ⟨_, store, evs, ran⟩ := row
  rcases (laid.ends fr.act at_.fn at_.body at_.site reached).exec ran with
    ⟨_, _, _, is, _⟩ | ⟨_, _, _, _, _, is, _⟩ | ⟨_, rfl, _⟩ | ⟨owned, _⟩
  · rw [is] at node
    exact (Option.some_ne_none _ node).elim
  · rw [is] at node
    exact (Option.some_ne_none _ node).elim
  · exact ⟨rfl, fun _ _ _ e => by cases e⟩
  · cases ctl <;> first
      | exact False.elim owned
      | exact ⟨rfl, fun _ _ _ e => by cases e⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]

/-- A launch at a node that calls nothing transfers to no activation, and what it
begins has no destination for a result. -/
theorem quiet_launch (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {j : Nat}
    (lt : j < p) {s : StrandId} {st : Strand P} {g : Frame P} {B : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) B) {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T}
    (at_ : AtNode prog r g.point gn k gf gb) (node : (gb.node k).callSite? = none) :
    (∀ entry args rel, ¬ RowAt c env (ms j) s st g (.tail entry args rel)) ∧ ∀ d, ¬ InResult (ms (j + 1)) B d := by
  obtain ⟨_, _, _, _, there, reached⟩ := beginner run laid paths begins lt
  obtain ⟨rfl, rfl, rfl, rfl⟩ := at_.same there
  have stays : ∀ entry args rel, ¬ RowAt c env (ms j) s st g (.tail entry args rel) := fun _ _ _ row =>
    (quiet_control laid row at_ reached node).2 _ _ _ rfl
  refine ⟨stays, ?_⟩
  rintro d ⟨_, result, _⟩
  rcases result_named run lt begins result with ⟨ctl, row, _, mem, _⟩ | ⟨⟨_, _, _, row⟩, _⟩
  · rw [(quiet_control laid row at_ reached node).1] at mem
    cases mem
  · exact stays _ _ _ row

/-- A launch of members is at a node that calls nothing. -/
theorem launch_node (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {j : Nat}
    (lt : j < p) {s : StrandId} {st : Strand P} {g : Frame P} (frame : RunningFrame c env (ms j) s st g)
    {members : List (P × List (String × Held))} {cells : List Cell} {next : P} (site : AtSite c (ms j) st g members cells next)
    {i : Nat} {entry : P × List (String × Held)} (index : members[i]? = some entry) :
    ∃ gn k gf gb, AtNode prog r g.point gn k gf gb ∧ (gb.node k).callSite? = none := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := frame
  obtain ⟨fn, at_, _⟩ := (laid.frames_known paths.selfTail run j (Nat.le_of_lt lt) st
    (List.mem_of_find?_eq_some look)).1 g (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨_, _, _, _, store, evs, ran⟩ := site
  obtain ⟨k, gf, gb, at', _, none_, _⟩ := laid.overlaps at_ ⟨_, _, _, _, ran⟩
    (List.mem_map.mpr ⟨entry, List.mem_of_getElem? index, rfl⟩)
  exact ⟨fn, k, gf, gb, at', none_⟩

/-- While a member of a function's own body has a frame, so has the function. -/
theorem within_has (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {A B : ActId}
    (h : RunsWithin c env prog r ms p A B) {n : Nat} (upto : n ≤ p) (last : (ms n).hasFrame B) : (ms n).hasFrame A := by
  induction h with
  | self => exact last
  | member _ begins lt at_ node ih =>
    obtain ⟨y, hy, f, hf, act⟩ := id last
    have less := begun_later run begins lt .self upto
      (frame_allocated (run.started upto) hy (mem_framed.mpr ⟨f, hf, act⟩))
    exact ih (launcher_has run lt begins (quiet_launch run laid paths lt begins at_ node).1 less upto last)

/-- What an activation began runs statements of its own frames, or comes from a
call that such a frame was at. -/
theorem within_or_called (run : RunTo c env ms p) (laid : Laid prog c r) (paths : PathsResolveByStep prog r) {A x : ActId}
    (h : BegunFrom c env ms p A x) : RunsWithin c env prog r ms p A x ∨
      ∃ q s st fr B fn i f b, q < p ∧ BeginsAt c env (ms q) s st fr (ms (q + 1)) B ∧ AtNode prog r fr.point fn i f b ∧
        (b.node i).callSite? ≠ none ∧ RunsWithin c env prog r ms p A fr.act ∧ BegunFrom c env ms p B x := by
  induction h with
  | self => exact .inl .self
  | step _ begins lt ih =>
    rcases ih with within | ⟨q, s, st, fr, B, fn, i, f, b, qp, starts, at_, node, within, below⟩
    · obtain ⟨gn, k, gf, gb, at_, _⟩ := beginner run laid paths begins lt
      by_cases node : (gb.node k).callSite? = none
      · exact .inl (.member within begins lt at_ node)
      · exact .inr ⟨_, _, _, _, _, gn, k, gf, gb, lt, begins, at_, node, within, .self⟩
    · exact .inr ⟨q, s, st, fr, B, fn, i, f, b, qp, starts, at_, node, within, .step below begins lt⟩

end

/-! ## The frame of an access -/

section
variable {C P : Type} [Code C P]

/-- Frame `fr`, which strand `s₁` had ready to run after turn `q`, is the one whose
statement makes access `a`, which strand `s` makes for `x` in the step after turn
`t`: it began what led to `x`, at a node where `calls` holds; or it is of `x` and
runs its row in this step, had named the place for a result, or was the last of
`x` to run before a guard of its statement is read. -/
inductive RunsForAccess (c : C) (env : Env) (ms : Nat → Machine P) (p t : Nat) (s : StrandId) (x : ActId) (a : Access)
    (calls : Prop) (q : Nat) (s₁ : StrandId) (st : Strand P) (fr : Frame P) : Prop
  | call {B : ActId} (node : calls) (begins : BeginsAt c env (ms q) s₁ st fr (ms (q + 1)) B) (less : q < t)
      (below : BegunFrom c env ms p B x) : RunsForAccess c env ms p t s x a calls q s₁ st fr
  | row (now : q = t) (same : s₁ = s) (is : fr.act = x) : RunsForAccess c env ms p t s x a calls q s₁ st fr
  | result {ctl : Control P} {z : Place} (less : q < t) (is : fr.act = x)
      (idle : ∀ st' f, ¬ RunningFrame c env (ms t) s st' f) (row : RowAt c env (ms q) s₁ st fr ctl)
      (mem : z ∈ ctl.callWrites) (here : a.place = st.reached z) : RunsForAccess c env ms p t s x a calls q s₁ st fr
  | guard (less : q < t) (is : fr.act = x) (guard : GuardRead c env ms t s x a)
      (last : ∀ u, q < u → u < t → ∀ s' st' f, RunningFrame c env (ms u) s' st' f → f.act ≠ x) :
      RunsForAccess c env ms p t s x a calls q s₁ st fr

variable {c : C} {env : Env} {ms : Nat → Machine P} {p t q : Nat} {s s₁ : StrandId} {x : ActId} {a : Access}
  {st : Strand P} {fr : Frame P}

theorem GuardRead.idle (h : GuardRead c env ms t s x a) : ∀ st' f, ¬ RunningFrame c env (ms t) s st' f := by
  obtain ⟨y, _, _, _, _, _, _, _, look, _, _, mode, _⟩ := h
  rintro st' f ⟨_, _, look', _, mode', _⟩
  obtain rfl := Option.some.inj (look.symm.trans look')
  cases mode.symm.trans mode'

theorem GuardRead.has (h : GuardRead c env ms t s x a) : (ms t).hasFrame x := by
  obtain ⟨y, f, _, _, _, _, _, _, look, _, _, _, _, frames, is, _⟩ := h
  exact ⟨y, List.mem_of_find?_eq_some look, f, by rw [frames]; exact List.mem_cons_self, is⟩

theorem RunsForAccess.executing {calls : Prop} (h : RunsForAccess c env ms p t s x a calls q s₁ st fr) :
    Executing c env ms p fr.act q s₁ st fr t s x := by
  cases h with
  | call _ begins less below => exact .inr ⟨less, .inl ⟨_, begins, below⟩⟩
  | row now _ _ => exact .inl now
  | result less is idle _ _ _ => exact .inr ⟨less, .inr ⟨is.symm, idle⟩⟩
  | guard less is guard _ => exact .inr ⟨less, .inr ⟨is.symm, guard.idle⟩⟩

end

section
variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]

/-- Owed by #2477 [EFF-2]: let function `A` be passed the place of an access that a
member of its own body makes, or an activation begun from the member. The node
of the member's frame that the execution gives for the access (`RunsForAccess`)
contributes a path that starts at a parameter and covers the access, a write by
a written path. The parameter is read at `A`, the positions and targets are the
frame's own. The path is read in the store in which the frame ran the node, or,
for a guard, in the one in which the guard is read. -/
def MemberNodesCover (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p : Nat) : Prop :=
  ∀ (t n : Nat) (s : StrandId) (x : ActId) (a : Access) (A : ActId) (q : Nat) (s₁ : StrandId) (st : Strand P) (fr : Frame P)
    (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T), t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    ¬ PassedHandBack c r env ms t n s x a → FunctionAt c env ms p A → PassedTo c env r ms p A t a.place →
    RunsWithin c env prog r ms p A fr.act → fr.act ≠ A → (ms q).hasFrame A → RunningFrame c env (ms q) s₁ st fr →
    AtNode prog r fr.point fn i f b → RunsForAccess c env ms p t s x a ((b.node i).callSite? ≠ none) q s₁ st fr →
    i < b.nodes.length ∧ ∃ X ∈ nodeContributes prog b i, (a.writes = true → X.write = true) ∧
      (∃ y, X.path.root = .refParam y) ∧ ∃ e, (e = q ∨ e = t ∧ x = fr.act ∧ GuardRead c env ms t s x a) ∧
        (r.states fn i).CoversDuring (r.val (ms q) fr) (ms e).store A (r.targets (ms q) fr) a.writes
          (X.path.upTo (anchorSteps X.path.steps).length) a.place

end

section
variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {prog : Prog T K} {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {ms : Nat → Machine SourcePt} {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}

/-- The frame that last ran a row of an activation before a guard of its
statement is read is at a node. -/
theorem guard_frame (R : CausePremises prog c r env ms p) (tp : t < p) (no : ¬ SuppliedRun r ms p x)
    (guard : GuardRead c env ms t s x a) :
    ∃ q s₁ st fr fn i f b, q < t ∧ RunningFrame c env (ms q) s₁ st fr ∧ fr.act = x ∧ AtNode prog r fr.point fn i f b ∧
      ∀ u, q < u → u < t → ∀ s' st' f, RunningFrame c env (ms u) s' st' f → f.act ≠ x := by
  have le := Nat.le_of_lt tp
  have now := guard.has
  obtain ⟨w, f₀, rest, _, _, _, _, _, look, _, _, waits, _, frames, is, _⟩ := guard
  have wait : w.mode ≠ .run := by
    rw [waits]
    intro e
    cases e
  obtain ⟨q₀, lt₀, s₀, st₀, f₁, run₀, act₀⟩ := (CalleeRows.carried R.run t le s w look (.inr wait)).head wait f₀ rest frames
  obtain ⟨q, less, ⟨s₁, st, fr, run, rfl⟩, last⟩ := last_before
    (Q := fun u => ∃ s' st' f, RunningFrame c env (ms u) s' st' f ∧ f.act = x) t ⟨q₀, lt₀, s₀, st₀, f₁, run₀, act₀.trans is⟩
  have later : ∀ u, q < u → u < t → ∀ s' st' f, RunningFrame c env (ms u) s' st' f → f.act ≠ fr.act :=
    fun u gt lt s' st' f run' act => last u gt lt ⟨s', st', f, run', act⟩
  have qp : q < p := Nat.lt_trans less tp
  have going : (ms (q + 1)).ended = none := by
    obtain ⟨_, next⟩ := R.run.2 (q + 1) (by omega)
    exact LateSteps.goingBefore next
  obtain ⟨_, _, look₁, owes, mode, rest₁, frames₁⟩ := id run
  rcases ready_steps R.run qp going run with own | still
  · rcases at_row R.run R.laid R.paths (Nat.le_of_lt qp) run no with ⟨fn, i, f, b, at_, _⟩ | nodeless
    · exact ⟨q, s₁, st, fr, fn, i, f, b, less, run, rfl, at_, later⟩
    · obtain ⟨store, evs, ctl, _, _, ran, _⟩ := ReplaySteps.rowNext own look₁ owes mode frames₁
      obtain ⟨_, rfl⟩ := nodeless _ _ _ ran
      obtain ⟨y, hy, f, hf, act⟩ := frame_between R.run (Nat.le_succ q) less le (running_has run) now
      exact (left_gone run own going ran (.inl ⟨_, rfl⟩) y hy (mem_framed.mpr ⟨f, hf, act⟩)).elim
  · rcases Nat.lt_or_ge (q + 1) t with before | ge
    · exact (later (q + 1) (Nat.lt_succ_self q) before _ _ _ still rfl).elim
    · exfalso
      have eq : q + 1 = t := by omega
      rw [eq] at still
      obtain ⟨_, _, look₂, _, _, _, _⟩ := still
      have W := FrameReach.struct_reaches (R.run.started le)
      have ids := (W.apart st (List.mem_of_find?_eq_some look₂) w (List.mem_of_find?_eq_some look) fr.act
        (List.mem_append_left _ (head_framed frames₁))).1 fr.act
        (List.mem_append_left _ (mem_framed.mpr ⟨f₀, by rw [frames]; exact List.mem_cons_self, is⟩)) rfl
      have same : s₁ = s := (Lineage.foundId look₂).symm.trans (ids.trans (Lineage.foundId look))
      rw [same] at look₂
      obtain rfl := Option.some.inj (look₂.symm.trans look)
      exact wait mode

/-- **The frame of an access made under a member.** Member `A` was launched at a
node of `g` that calls nothing. An access made for `A` or one begun from it, at
a place that the activation of `g` was passed, is what a member of its own
body combines, or is made by one frame of such a member, at a node, while the
activation of `g` still has its frame. -/
theorem member_runs (R : CausePremises prog c r env ms p) (tp : t < p) (made : MadeAt ms t n s x a)
    (named : ¬ OwnRelease (ms t) s a) (ordinary : ¬ PassedHandBack c r env ms t n s x a) {j : Nat} {z : StrandId}
    {st₀ : Strand SourcePt} {g : Frame SourcePt} {A : ActId} (begins : BeginsAt c env (ms j) z st₀ g (ms (j + 1)) A)
    (jp : j < p) {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb)
    (node₀ : (gb.node k).callSite? = none) (below : BegunFrom c env ms p A x)
    (passed : PassedTo c env r ms p g.act t a.place) :
    (JoinReduces (ms t) s a.place ∧ RunsWithin c env prog r ms p g.act x ∧ (ms t).hasFrame g.act) ∨
      ∃ q s₁ st fr fn i f b, RunningFrame c env (ms q) s₁ st fr ∧ RunsWithin c env prog r ms p g.act fr.act ∧
        fr.act ≠ g.act ∧ (ms q).hasFrame g.act ∧ AtNode prog r fr.point fn i f b ∧
        RunsForAccess c env ms p t s x a ((b.node i).callSite? ≠ none) q s₁ st fr := by
  have le := Nat.le_of_lt tp
  have start : RunsWithin c env prog r ms p g.act A := .member .self begins jp at₀ node₀
  have other : ∀ {B : ActId}, RunsWithin c env prog r ms p A B → B ≠ g.act := by
    rintro B within rfl
    exact Nat.lt_irrefl j (begun_later R.run begins jp within.begun (Nat.le_of_lt jp) (running_allocated begins.running))
  have has : ∀ {B : ActId} {u : Nat}, RunsWithin c env prog r ms p A B → u ≤ p → (ms u).hasFrame B →
      (ms u).hasFrame g.act := fun within up last => within_has R.run R.laid R.paths (start.trans within) up last
  obtain ⟨y, look, act⟩ := made.actor
  have al := actor_allocated (R.run.started le) (List.mem_of_find?_eq_some look) act
  rcases within_or_called R.run R.laid R.paths below with within |
    ⟨q, s₁, st, fr, B, fn, i, f, b, qp, starts, at_, node, within, under⟩
  case inr =>
    exact .inr ⟨q, s₁, st, fr, fn, i, f, b, starts.running, start.trans within, other within,
      has within (Nat.le_of_lt qp) (running_has starts.running), at_,
      .call node starts (begun_later R.run starts qp under le al) under⟩
  have launched : ∃ h u w f fn i f' b, h < p ∧ BeginsAt c env (ms h) u w f (ms (h + 1)) x ∧ AtNode prog r f.point fn i f' b ∧
      (b.node i).callSite? = none := by
    cases within with
    | self => exact ⟨_, _, _, _, _, _, _, _, jp, begins, at₀, node₀⟩
    | member _ begins lt at_ node => exact ⟨_, _, _, _, _, _, _, _, lt, begins, at_, node⟩
  obtain ⟨h, _, _, _, _, _, _, _, hp, launch, at₁, node₁⟩ := launched
  have no : ¬ SuppliedRun r ms p x := fun supplied => by
    obtain ⟨_, some_⟩ := supplied_call R.run R.laid R.paths launch hp supplied at₁
    rw [node₁] at some_
    cases some_
  rcases R.base_cause tp made named launch hp no (passed.under (start.trans within).begun) with
    (⟨w, fr, fn, i, f, b, run, rfl, _, at_⟩ | transfer) | ⟨result, _⟩ |
    ⟨idle, q, s₁, st, fr, ctl, less, _, row, rfl, d, mem, here⟩ | ⟨red, now⟩ | guard
  · exact .inr ⟨t, s, w, fr, fn, i, f, b, run, start.trans within, other within, has within le (running_has run), at_,
      .row rfl rfl rfl⟩
  · exact (ordinary transfer).elim
  · exact ((quiet_launch R.run R.laid R.paths hp launch at₁ node₁).2 _ result).elim
  · have qp : q ≤ p := by omega
    rcases at_row R.run R.laid R.paths qp row.1 no with ⟨fn, i, f, b, at_, _⟩ | nodeless
    · exact .inr ⟨q, s₁, st, fr, fn, i, f, b, row.1, start.trans within, other within, has within qp (running_has row.1),
        at_, .result less rfl idle row mem here⟩
    · obtain ⟨_, _, _, ran⟩ := row
      obtain ⟨_, rfl⟩ := nodeless _ _ _ ran
      cases mem
  · exact .inl ⟨red, start.trans within, has within le now⟩
  · obtain ⟨q, s₁, st, fr, fn, i, f, b, less, run, rfl, at_, last⟩ := guard_frame R tp no guard
    exact .inr ⟨q, s₁, st, fr, fn, i, f, b, run, start.trans within, other within,
      has within (by omega) (running_has run), at_, .guard less rfl guard last⟩

/-- At the enclosing function the access lies under a path of the node of that
frame, or is what a join combines. -/
theorem MemberNodesCover.parent (cover : MemberNodesCover prog c r env ms p) (R : CausePremises prog c r env ms p)
    (tp : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a) {j : Nat} {z : StrandId}
    {st₀ : Strand SourcePt} {g : Frame SourcePt} {A : ActId} (begins : BeginsAt c env (ms j) z st₀ g (ms (j + 1)) A)
    (jp : j < p) {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} (at₀ : AtNode prog r g.point gn k gf gb)
    (node₀ : (gb.node k).callSite? = none) (below : BegunFrom c env ms p A x) :
    ParentPath prog c r env ms p j t s x g a := by
  intro function passed
  rcases member_runs R tp made named ordinary begins jp at₀ node₀ below passed with join |
    ⟨q, s₁, st, fr, fn, i, f, b, run, within, other, has, at_, runs⟩
  · exact .inr (.inr join)
  obtain ⟨bound, X, mem, write, root, e, when, cov⟩ :=
    cover t n s x a g.act q s₁ st fr fn i f b tp made named ordinary function passed within other has run at_ runs
  refine .inr (.inl ⟨q, s₁, st, fr, fn, i, f, b, X, run, within, at_, runs.executing, bound, mem, write, root, e,
    ?_, ?_, cov⟩)
  · rcases when with eq | ⟨eq, is, guard⟩
    · exact .inl eq
    · obtain ⟨y, _, _, o, h, seen, next, _, look, _, _, mode, _⟩ := guard
      exact .inr ⟨eq, is, y, o, h, seen, next, look, mode⟩
  · rcases when with rfl | ⟨rfl, is, guard⟩
    · exact has
    · exact within_has R.run R.laid R.paths within (Nat.le_of_lt tp) (is ▸ guard.has)

end

#print axioms launcher_has
#print axioms within_has
#print axioms guard_frame
#print axioms member_runs
#print axioms MemberNodesCover.parent

end Kernel.CallProof
