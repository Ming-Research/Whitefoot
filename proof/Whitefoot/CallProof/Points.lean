module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.CallProof.NodeEnds
public import Whitefoot.CallStatements
public import Whitefoot.OwnProofs.Common

/-!
# The function of each activation, and the chain of waiting functions

Every frame an execution of an accepted program's code reaches is at a point
of one function: at a node the function's entry reaches, where a member of the
function ends, or in the definition the build supplies for it (`At`). Where a
frame's function waits, so does the function of the frame below it, and a
strand at a host wait is in a waiting function; and the guard of the atomic
statement a strand is at stops for no reason chapter 9 excludes (`Chained`,
`chained`). The
invariant is one induction over `step_moves`.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {T K C P : Type}

/-- Point `pt` belongs to function `fn`: it is at a node the entry of the
function's body reaches, where a member of the function ends, or in its
supplied definition. -/
inductive At (prog : Prog T K) (r : Realization T P) (pt : P) (fn : String) : Prop where
  | node {f : Fn T K} {b : BodyView T} {i : Nat} : prog.fn? fn = some f → f.body = some b →
      r.site pt = some (fn, i) → i ∈ reachableVertices b → At prog r pt fn
  | ended : r.memberEnd pt = some fn → At prog r pt fn
  | supplied {f : Fn T K} : prog.fn? fn = some f → f.body = none → f.host = false → r.supplied pt = some fn →
      At prog r pt fn

/-- Function `fn` waits. -/
def FnWaits (prog : Prog T K) (fn : String) : Prop := ∀ f, prog.fn? fn = some f → f.boundary.waits = true

/-- The frames below one of function `fn`: each is at a point of a function,
which waits where the function above it does. -/
def Below (prog : Prog T K) (r : Realization T P) : String → List (Frame P) → Prop
  | _, [] => True
  | fn, g :: gs => ∃ gn, At prog r g.point gn ∧ (FnWaits prog fn → FnWaits prog gn) ∧ Below prog r gn gs

/-- What holds of a strand's frames in its mode. -/
def Chained (prog : Prog T K) (r : Realization T P) (md : Mode P) : List (Frame P) → Prop
  | [] => header? md = none
  | f :: fs => ∃ fn, At prog r f.point fn ∧ (∀ n, next? md = some n → At prog r n fn) ∧
      (hosting md = true → FnWaits prog fn) ∧
      (∀ h, header? md = some h → ∀ seen, TestEnds (fun why => ¬ L6Stuck why) (h.test seen)) ∧
      Below prog r fn fs

theorem fn_name {prog : Prog T K} {fn : String} {f : Fn T K} (h : prog.fn? fn = some f) : f.name = fn := by
  have h : (f.name == fn) = true := List.find?_some (p := fun g : Fn T K => g.name == fn) h
  exact beq_iff_eq.mp h

section
variable {prog : Prog T K} {r : Realization T P}

/-- Where a control at a point of `fn` goes: on in `fn`, to entries of `fn`'s
members, to a callee that waits only where `fn` does, or, by a self-tail
transfer, to a point of `fn`; it waits for the host only where `fn` waits; and
the guard of an atomic statement it begins is judged with it. -/
structure Goes (prog : Prog T K) (r : Realization T P) (fn : String) (ctl : Control P) : Prop where
  on : ∀ n ∈ ctl.continuations, At prog r n fn
  member : ∀ n ∈ ctl.memberEntries, At prog r n fn
  call : ∀ e args dests resume, ctl = .call e args dests resume →
    ∃ gn, At prog r e gn ∧ (FnWaits prog gn → FnWaits prog fn)
  start : ∀ e args dest next walk, ctl = .start e args dest next walk → ∃ gn, At prog r e gn
  tail : ∀ e args rel, ctl = .tail e args rel → At prog r e fn
  host : ∀ g args dest writes next, ctl = .host g args true dest writes next → FnWaits prog fn
  guard : ∀ o h next, ctl = .atomicBegin o h next → ∀ seen, TestEnds (fun why => ¬ L6Stuck why) (h.test seen)

/-- A control no node kind owns, or a return, enters no activation and waits
for no host. -/
theorem Goes.quiet {fn : String} {ctl : Control P} (on : ∀ n ∈ ctl.continuations, At prog r n fn)
    (member : ∀ n ∈ ctl.memberEntries, At prog r n fn) (kind : ownedByNoKind ctl ∨ ∃ vs, ctl = .ret vs) :
    Goes prog r fn ctl := by
  refine ⟨on, member, ?_, ?_, ?_, ?_, ?_⟩
  case refine_5 =>
    intro o a next eq
    subst eq
    rcases kind with kind | ⟨_, kind⟩
    · exact kind
    · cases kind
  all_goals
    intros
    subst_vars
    rcases kind with kind | ⟨_, kind⟩
    · exact False.elim kind
    · cases kind

/-- Frames each at a point of `fn` over a frame of `fn`. -/
theorem below_members {fn : String} {gs rest : List (Frame P)} (at_ : ∀ g ∈ gs, At prog r g.point fn)
    (h : Below prog r fn rest) : Below prog r fn (gs ++ rest) := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    exact ⟨fn, at_ g List.mem_cons_self, id, ih fun x hx => at_ x (List.mem_cons_of_mem _ hx)⟩

/-- A strand that runs rows, its head at a point of `fn`. -/
theorem chained_run {fn : String} {f : Frame P} {gs : List (Frame P)} (at_ : At prog r f.point fn)
    (rest : Below prog r fn gs) : Chained prog r .run (f :: gs) :=
  ⟨fn, at_, fun _ e => (by cases e), fun e => (by cases e), fun _ e => (by cases e), rest⟩

/-- A strand that runs rows, over frames of `fn`. -/
theorem below_run {fn : String} {gs : List (Frame P)} (h : Below prog r fn gs) : Chained prog r .run gs := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    obtain ⟨gn, at_, _, rest⟩ := h
    exact chained_run at_ rest

/-- Each frame of a chain is at a point of a function; where the first
waits, so does each. -/
theorem below_all {fn : String} {gs : List (Frame P)} (h : Below prog r fn gs) :
    ∀ g ∈ gs, ∃ gn, At prog r g.point gn ∧ (FnWaits prog fn → FnWaits prog gn) := by
  induction gs generalizing fn with
  | nil => exact fun _ hg => by cases hg
  | cons f gs ih =>
    obtain ⟨gn, at_, waits, rest⟩ := h
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨gn, at_, waits⟩
    · obtain ⟨hn, at', waits'⟩ := ih rest g hg
      exact ⟨hn, at', fun w => waits' (waits w)⟩

theorem chained_all {md : Mode P} {gs : List (Frame P)} (h : Chained prog r md gs) :
    ∀ g ∈ gs, ∃ gn, At prog r g.point gn ∧ (hosting md = true → FnWaits prog gn) := by
  cases gs with
  | nil => exact fun _ hg => by cases hg
  | cons f gs =>
    obtain ⟨fn, at_, _, waits, _, rest⟩ := h
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨fn, at_, waits⟩
    · obtain ⟨gn, at', waits'⟩ := below_all rest g hg
      exact ⟨gn, at', fun w => waits' (waits w)⟩

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env}

/-- The premises of the statements about points. -/
structure Laid (prog : Prog T K) (c : C) (r : Realization T P) : Prop where
  accepted : Accepted prog r.states
  nodes : CallNodesRealized c prog r
  structural : ControlCellsStructural c prog r
  members : MembersRealized c prog r
  supplied : SuppliedCodeConfined c prog r

/-- A node an accepted body's entry reaches is no normal exit, and it passes
the judgment of its kind. -/
theorem Laid.node (h : Laid prog c r) {fn : String} {f : Fn T K} {b : BodyView T} {i : Nat}
    (hf : prog.fn? fn = some f) (hb : f.body = some b) (hi : i ∈ reachableVertices b) :
    i ≠ b.normalExit ∧ nodeCheck prog f.boundary (r.states f.name i) i (b.node i) = none := by
  obtain ⟨exits, nodes⟩ := accepted_body h.accepted hf hb
  exact ⟨fun e => exit_unreachable exits (e ▸ hi), nodes i⟩

/-- How a frame's row ends at a node. -/
theorem Laid.ends (h : Laid prog c r) {fn : String} {f : Fn T K} {b : BodyView T} {i : Nat} {pt : P}
    (act : ActId) (hf : prog.fn? fn = some f) (hb : f.body = some b) (hs : r.site pt = some (fn, i))
    (hi : i ∈ reachableVertices b) :
    RowEnds (NodeCtl prog r f (b.node i)) (NodeOut (b.node i)) (Code.rowAt c pt act) := by
  obtain ⟨ni, ok⟩ := h.node hf hb hi
  refine node_ends (h.nodes pt act fn i f b hs hf hb) ni fun mode t e => ?_
  rw [e] at ok
  exact forwards_one ok

/-- The entry of a function of the program that no host module declares is a
point of it. -/
theorem Laid.entry (h : Laid prog c r) {fn : String} {f : Fn T K} {e : P} (hf : prog.fn? fn = some f)
    (host : f.host = false) (he : r.entry fn = some e) : At prog r e fn := by
  cases body : f.body with
  | some b => exact .node hf body (h.structural.2.1 fn f b e hf body he) (entry_reachable b)
  | none => exact .supplied hf body host ((h.supplied.2 fn f hf body host).1 e he)

theorem Laid.goes (h : Laid prog c r) {f : Frame P} {fn : String} {ctl : Control P} (at_ : At prog r f.point fn)
    (ends : Ends c f ctl) : Goes prog r fn ctl := by
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd b i hf hb hs hi =>
    obtain ⟨next, member⟩ := (h.structural.2.2.1 f.point f.act fn i fd b hs hf hb).exec ran
    have numbered := h.structural.2.2.2 fn fd b hf hb
    have on : ∀ n ∈ ctl.continuations, At prog r n fn := by
      intro n hn
      rcases next n hn with ⟨j, site, edge⟩ | ended
      · exact .node hf hb site (reachable_succ numbered hi edge)
      · exact .ended ended
    have member : ∀ n ∈ ctl.memberEntries, At prog r n fn := by
      intro n hn
      rcases member n hn with ⟨j, site, reached⟩ | ended
      · exact .node hf hb site reached
      · exact .ended ended
    obtain ⟨_, ok⟩ := h.node hf hb hi
    rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, node, found, calls⟩ |
        ⟨site, x, e, args, rel, node, rfl, entry⟩ | ⟨vs, rfl, _⟩ | ⟨other, _⟩
    · rw [node] at ok
      rcases calls with ⟨host, calls⟩ | ⟨host, e, args, entry, calls⟩
      · rcases calls with ⟨args, dest, writes, n, rfl⟩ | ⟨_, args, status, _, rfl⟩
        · refine ⟨on, member, by intros; contradiction, by intros; contradiction, by intros; contradiction, ?_,
            by intros; contradiction⟩
          · intro g args' dest' writes' n' eq g' found'
            injection eq with _ _ waits
            obtain rfl := Option.some.inj (hf.symm.trans found')
            exact call_waits ok found waits
        · exact ⟨on, member, by intros; contradiction, by intros; contradiction, by intros; contradiction,
            by intros; contradiction, by intros; contradiction⟩
      · have at_ := h.entry found host entry
        rcases calls with ⟨_, dests, resume, rfl, _⟩ | ⟨_, dest, n, walk, rfl, _⟩
        · refine ⟨on, member, ?_, by intros; contradiction, by intros; contradiction,
            by intros; contradiction, by intros; contradiction⟩
          intro e' args' dests' resume' eq
          injection eq with eq
          subst eq
          refine ⟨site.callee, at_, fun waits g found' => ?_⟩
          obtain rfl := Option.some.inj (hf.symm.trans found')
          exact call_waits ok found (waits callee found)
        · refine ⟨on, member, by intros; contradiction, ?_, by intros; contradiction,
            by intros; contradiction, by intros; contradiction⟩
          intro e' args' dest' n' walk' eq
          injection eq with eq
          subst eq
          exact ⟨site.callee, at_⟩
    · refine ⟨on, member, by intros; contradiction, by intros; contradiction, ?_,
        by intros; contradiction, by intros; contradiction⟩
      intro e' args' rel' eq
      injection eq with eq
      subst eq
      rw [fn_name hf] at entry
      exact .node hf hb (h.structural.2.1 fn fd b e hf hb entry) (entry_reachable b)
    · exact .quiet on member (.inr ⟨vs, rfl⟩)
    · exact .quiet on member (.inl other)
  | ended e =>
    have row := (h.members.1 f.point fn e).2.2.2 f.act
    rw [row] at ran
    have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs ctl := ran
    cases ran
    exact .quiet (fun _ hn => by cases hn) (fun _ hn => by cases hn) (.inr ⟨_, rfl⟩)
  | @supplied fd hf hb host hs =>
    rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨kind, none_, on⟩ | ⟨vs, rfl, _⟩
    · exact .quiet (fun n hn => .supplied hf hb host (on n hn)) (fun n hn => by rw [none_] at hn; cases hn) (.inl kind)
    · exact .quiet (fun _ hn => by cases hn) (fun _ hn => by cases hn) (.inr ⟨_, rfl⟩)

theorem Laid.move (h : Laid prog c r) {fs gs : List (Frame P)} {md md' : Mode P} {new : ActId → Prop}
    (move : Move c new fs md gs md') (old : Chained prog r md fs) : Chained prog r md' gs := by
  cases move with
  | still next host head =>
    cases fs with
    | nil => exact head.trans old
    | cons f fs =>
      obtain ⟨fn, at_, on, waits, guard, rest⟩ := old
      exact ⟨fn, at_, fun n e => on n (next ▸ e), fun e => waits (host ▸ e), fun h e => guard h (head ▸ e), rest⟩
  | leave next =>
    obtain ⟨fn, _, on, _, _, rest⟩ := old
    exact chained_run (on _ next) rest
  | leaveNone => rfl
  | next ends mem =>
    obtain ⟨fn, at_, _, _, _, rest⟩ := old
    exact chained_run ((h.goes at_ ends).on _ mem) rest
  | enter ends mem next host head place =>
    obtain ⟨fn, at_, _, _, _, rest⟩ := old
    have goes := h.goes at_ ends
    refine ⟨fn, ?_, fun n e => ?_, fun e => ?_, fun a e => ?_, rest⟩
    · rcases place with rfl | rfl
      · exact at_
      · exact goes.on _ mem
    · obtain rfl := Option.some.inj (next.symm.trans e)
      exact goes.on _ mem
    · obtain ⟨g, args, dest, writes, n, eq⟩ := host e
      exact goes.host _ _ _ _ _ eq
    · obtain ⟨o, n, eq⟩ := head a e
      exact goes.guard _ _ _ eq
  | call ends _ =>
    obtain ⟨fn, at_, _, _, _, rest⟩ := old
    have goes := h.goes at_ ends
    obtain ⟨gn, entry, waits⟩ := goes.call _ _ _ _ rfl
    exact chained_run entry ⟨fn, goes.on _ (List.mem_singleton.mpr rfl), waits, rest⟩
  | inOrder ends points =>
    obtain ⟨fn, at_, _, _, _, rest⟩ := old
    have goes := h.goes at_ ends
    exact below_run (fn := fn) (below_members (fun g hg => goes.member _ (points g hg).1)
      ⟨fn, goes.on _ (List.mem_singleton.mpr rfl), id, rest⟩)
  | ret ends =>
    obtain ⟨fn, _, _, _, _, rest⟩ := old
    exact below_run rest
  | tail ends _ =>
    obtain ⟨fn, at_, _, _, _, rest⟩ := old
    exact chained_run ((h.goes at_ ends).tail _ _ _ rfl) rest

theorem Laid.born (h : Laid prog c r) {fs : List (Frame P)} {md : Mode P} {y : Strand P} {new : ActId → Prop}
    (born : Born c new fs y) (old : Chained prog r md fs) : Chained prog r y.mode y.frames := by
  obtain ⟨mode, f, rest, g, rfl, frames, _, _, how⟩ := born
  obtain ⟨fn, at_, _⟩ := old
  rw [mode, frames]
  rcases how with ⟨e, args, dest, next, walk, ends, rfl, _⟩ | ⟨members, cells, next, ends, mem, _⟩
  · obtain ⟨gn, entry⟩ := (h.goes at_ ends).start _ _ _ _ _ rfl
    exact chained_run entry trivial
  · exact chained_run ((h.goes at_ ends).member _ mem) trivial

/-- In every execution of an accepted program's code, each strand's frames
are at points of functions, each waiting where the one above it does, and a
strand that waits for a host is in a waiting function [WAIT-1]. -/
theorem Laid.chained (h : Laid prog c r) {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, Chained prog r st.mode st.frames := by
  refine reaches_invariant (fun m => ∀ st ∈ m.strands, Chained prog r st.mode st.frames) ?_ ?_ reach
  · intro st mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨fn, f, b, hf, hb, _, site⟩ := h.structural.1
    exact chained_run (.node hf hb site (entry_reachable b)) trivial
  · intro m n src _ old step y mem
    rcases step_moves step y mem with same | ⟨x, hx, ⟨move, _⟩ | born⟩
    · exact old y same
    · exact h.move move (old x hx)
    · exact h.born born (old x hx)

/-- A point at a node belongs to the node's function alone, and the entry of
its body reaches the node. -/
theorem Laid.at_site (h : Laid prog c r) {pt : P} {gn fn : String} {i : Nat} (at_ : At prog r pt gn)
    (site : r.site pt = some (fn, i)) :
    gn = fn ∧ ∃ f b, prog.fn? fn = some f ∧ f.body = some b ∧ i ∈ reachableVertices b := by
  cases at_ with
  | node hf hb hs hi =>
    rw [hs] at site
    cases site
    exact ⟨rfl, _, _, hf, hb, hi⟩
  | ended e =>
    rw [(h.members.1 pt gn e).1] at site
    cases site
  | supplied _ _ _ hs =>
    rw [h.supplied.1 pt (by rw [hs]; exact Option.some_ne_none _)] at site
    cases site

/-- The entry of a body reaches the node a running frame is at. -/
theorem Laid.reached (h : Laid prog c r) {m : Machine P} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String}
    {i : Nat} {f : Fn T K} {b : BodyView T} (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b) : i ∈ reachableVertices b := by
  obtain ⟨past, _, here, _, _, rest, frames⟩ := run
  have chain := h.chained past st (List.mem_of_find?_eq_some here)
  rw [frames] at chain
  obtain ⟨_, at_, _⟩ := chain
  obtain ⟨_, f', b', hf', hb', reached⟩ := h.at_site at_ site
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  exact reached

end

section
variable [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId} {st : Strand P}

theorem control_calm {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff : List Effect} :
    applyControl env m st f fs ctl accs eff ≠ .stop (.waits .host) := by
  intro h
  cases ctl <;> simp only [applyControl] at h <;> (repeat' split at h) <;> cases h

theorem pending_calm {p : Pending} : pendingStep m st p ≠ .stop (.waits .host) := by
  intro h
  cases p <;> simp only [pendingStep] at h <;> (repeat' split at h) <;> cases h

theorem atomic_calm {o : ObjId} {a : Atomic} {seen : List (Held × Nat)} {next : P} :
    atomicStep m st o a seen next ≠ .stop (.waits .host) := by
  intro h
  simp only [atomicStep] at h
  repeat' split at h
  all_goals cases h

/-- A strand stopped for a host's outcome is at a host call. -/
theorem host_stop (here : m.strand? s = some st) (stop : stepStrand c env m s = .stop (.waits .host)) :
    hosting st.mode = true := by
  cases mode : st.mode with
  | host => rfl
  | _ =>
    exfalso
    unfold stepStrand at stop
    rw [here] at stop
    dsimp only at stop
    split at stop
    · cases stop
    · split at stop
      · cases stop
      · split at stop
        · cases stop
        · split at stop
          · exact pending_calm stop
          · rw [mode] at stop
            dsimp only at stop
            first
              | exact atomic_calm stop
              | (unfold rowStep at stop
                 split at stop
                 · cases stop
                 · split at stop
                   · cases stop
                   · exact control_calm stop)
              | (repeat' split at stop
                 all_goals cases stop)

end

/-- FN-11: `CompletesByReturn`. -/
theorem completesByReturn : CompletesByReturn := by
  intro T K C P _ _ _ _ _ prog c r env m st fr fn f b accepted realized structural members supplied reach mem frame
    hf hb site
  have h : Laid prog c r := ⟨accepted, realized.1, structural, members, supplied⟩
  obtain ⟨gn, at_, _⟩ := chained_all (h.chained reach st mem) fr frame
  obtain ⟨_, f', b', hf', hb', reached⟩ := h.at_site at_ site
  obtain rfl := Option.some.inj (hf.symm.trans hf')
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  exact (h.node hf hb reached).1 rfl

/-- WAIT-1: `WaitingOnlyUnderWaiting`. -/
theorem waitingOnlyUnderWaiting : WaitingOnlyUnderWaiting := by
  intro T K C P _ _ _ _ _ prog c r env m s st accepted realized structural members supplied reach stop here fr frame
    fn i f site hf
  have h : Laid prog c r := ⟨accepted, realized.1, structural, members, supplied⟩
  obtain ⟨gn, at_, waits⟩ := chained_all (h.chained reach st (List.mem_of_find?_eq_some here)) fr frame
  obtain ⟨rfl, _⟩ := h.at_site at_ site
  exact waits (host_stop here stop) f hf

end CallProof
end Kernel
