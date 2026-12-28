import Whitefoot.CallProof.Points
import Whitefoot.CallProof.Reasons

/-!
# A return has one result for each destination

Wherever a frame has destinations, or the result of the context its strand
runs has one, the frame is at a point of a function that returns as many
values as there are destinations, and at no point where a member ends
(`Paid`). A call gives its callee one destination for each result; a self-tail
transfer keeps the destinations and the function. The invariant is a second
induction over `step_moves`, beside the one of `Points.lean`.
-/

namespace Kernel
namespace CallProof

variable {T K C P : Type}

/-- Destinations `ds` are as many as the values the function at point `pt`
returns, where there are any, and no member ends at the point or goes on from
it. -/
def Paid (prog : Prog T K) (r : Realization T P) (ds : List Place) (pt : P) : Prop :=
  ds ≠ [] → r.inMember pt = none ∧ r.memberEnd pt = none ∧
    ∃ fn f, At prog r pt fn ∧ prog.fn? fn = some f ∧ ds.length = f.boundary.results.length

/-- Every frame of a strand whose context's result goes to `to` has its
destinations paid. -/
def AllPaid (prog : Prog T K) (r : Realization T P) (to : Option Place) : List (Frame P) → Prop
  | [] => True
  | f :: fs => Paid prog r (dueOf to fs f) f.point ∧ AllPaid prog r to fs

/-- `AllPaid`, and the head's destinations are paid where its mode goes on. -/
def HeadPaid (prog : Prog T K) (r : Realization T P) (to : Option Place) (md : Mode P) : List (Frame P) → Prop
  | [] => True
  | f :: fs => (∀ n, next? md = some n → Paid prog r (dueOf to fs f) n) ∧ AllPaid prog r to (f :: fs)

/-- The function a start with a destination enters returns one value, which
`Laid.starts_paid` (`Progress.lean`) reads from `sourceCallEnds`. -/
def StartsPaid [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (f : Frame P) (fn : String) (e : P) (args : List (String × Held)) (dest : Option Place) (next : P)
    (walk : Option (Owned → List ObjId)), At prog r f.point fn → Ends c f (.start e args dest next walk) →
    Paid prog r dest.toList e

theorem headPaid_run {prog : Prog T K} {r : Realization T P} {to : Option Place} {gs : List (Frame P)}
    (h : AllPaid prog r to gs) : HeadPaid prog r to .run gs := by
  cases gs with
  | nil => trivial
  | cons g gs => exact ⟨fun _ e => (by cases e), h⟩

/-- Members in order over a frame owe nothing. -/
theorem paid_members {prog : Prog T K} {r : Realization T P} {to : Option Place} {f : Frame P}
    {fs gs : List (Frame P)} (none_ : ∀ g ∈ gs, g.dests = []) (h : AllPaid prog r to (f :: fs)) :
    AllPaid prog r to (gs ++ f :: fs) := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    refine ⟨fun due => ?_, ih fun x hx => none_ x (List.mem_cons_of_mem _ hx)⟩
    refine absurd ?_ due
    have over : ¬ (gs ++ f :: fs).isEmpty = true := by cases gs <;> simp
    show (if (gs ++ f :: fs).isEmpty = true then to.toList else g.dests) = []
    rw [ite_eq_right over]
    exact none_ g List.mem_cons_self

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env}

/-- A point of a supplied definition is in no member and where none ends. -/
theorem Laid.supplied_out [PointReading P] (h : Laid prog c r env) {pt : P} {fn : String} (hs : r.supplied pt = some fn) :
    r.inMember pt = none ∧ r.memberEnd pt = none := by
  have site := h.supplied.1 pt (by rw [hs]; exact Option.some_ne_none _)
  constructor
  · cases inside : r.inMember pt with
    | none => rfl
    | some g =>
      obtain ⟨i, at_⟩ := h.members.2.1 pt g inside
      rw [site] at at_
      cases at_
  · cases end_ : r.memberEnd pt with
    | none => rfl
    | some g =>
      have none_ := (h.members.1 pt g end_).2.1
      rw [hs] at none_
      cases none_

/-- A point outside a member goes on outside members. -/
theorem Laid.paid_on [PointReading P] (h : Laid prog c r env) {ds : List Place} {f : Frame P} {ctl : Control P} (ends : Ends c f ctl)
    (paid : Paid prog r ds f.point) {n : P} (mem : n ∈ ctl.continuations) : Paid prog r ds n := by
  intro due
  obtain ⟨inside, end_, fn, fd, at_, hf, count⟩ := paid due
  have on := (h.goes at_ ends).on n mem
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  have out : r.inMember n = none ∧ r.memberEnd n = none := by
    cases at_ with
    | @node _ b i hf hb hs _ =>
      exact ((h.members.2.2.2 f.point f.act fn i _ b hs hf hb).exec ran).2.2 inside n mem
    | ended e =>
      rw [end_] at e
      cases e
    | @supplied fd' hf hb host hs =>
      rcases ((h.supplied.2 fn fd' hf hb host).2 f.point f.act hs).exec ran with ⟨_, _, on⟩ | ⟨_, rfl, _⟩
      · exact h.supplied_out (on n mem)
      · cases mem
  exact ⟨out.1, out.2, fn, fd, on, hf, count⟩

theorem Laid.paid_entry [PointReading P] (h : Laid prog c r env) {ds : List Place} {fn : String} {f : Fn T K} {e : P}
    (hf : prog.fn? fn = some f) (host : f.host = false) (he : r.entry fn = some e)
    (count : ds.length = f.boundary.results.length) : Paid prog r ds e := fun _ =>
  ⟨(h.members.2.2.1 fn e he).1, (h.members.2.2.1 fn e he).2, fn, f, h.entry hf host he, hf, count⟩

theorem Laid.paid_call [PointReading P] (h : Laid prog c r env) {f : Frame P} {fn : String} {e : P} {args : List (String × Held)}
    {dests : List Place} {resume : P} (at_ : At prog r f.point fn) (ends : Ends c f (.call e args dests resume)) :
    Paid prog r dests e := by
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd b i hf hb hs hi =>
    rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, _, found, calls⟩ |
        ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, eq, _⟩ | other
    · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨host, e', args', entry, calls⟩
      · cases eq
      · cases eq
      · rcases calls with ⟨_, dests', resume', eq, count⟩ | ⟨_, _, _, _, eq, _⟩
        · cases eq
          exact h.paid_entry found host entry count
        · cases eq
    · cases eq
    · cases eq
    · exact False.elim other.1
  | ended end_ =>
    rw [(h.members.1 f.point fn end_).2.2.2 f.act] at ran
    have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs _ := ran
    cases ran
  | @supplied fd hf hb host hs =>
    rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨kind, _⟩ | ⟨_, eq, _⟩
    · exact False.elim kind
    · cases eq

theorem Laid.paid_tail [PointReading P] (h : Laid prog c r env) {ds : List Place} {f : Frame P} {e : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (ends : Ends c f (.tail e args rel))
    (paid : Paid prog r ds f.point) : Paid prog r ds e := by
  intro due
  obtain ⟨_, end_, fn, fd, at_, hf, count⟩ := paid due
  have to := (h.goes at_ ends).tail _ _ _ rfl
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd' b i hf' hb hs hi =>
    rcases (h.ends f.act hf' hb hs hi).exec ran with ⟨site, x, callee, _, found, calls⟩ |
        ⟨_, _, _, _, _, _, eq, entry⟩ | ⟨_, eq, _⟩ | other
    · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;>
        cases eq
    · cases eq
      rw [fn_name hf'] at entry
      exact ⟨(h.members.2.2.1 fn e entry).1, (h.members.2.2.1 fn e entry).2, fn, fd, to, hf, count⟩
    · cases eq
    · exact False.elim other.1
  | ended e' =>
    rw [end_] at e'
    cases e'
  | @supplied fd' hf' hb host hs =>
    rcases ((h.supplied.2 fn fd' hf' hb host).2 f.point f.act hs).exec ran with ⟨kind, _⟩ | ⟨_, eq, _⟩
    · exact False.elim kind
    · cases eq

/-- A return of a function gives one value for each destination paid for. -/
theorem Laid.paid_return [PointReading P] (h : Laid prog c r env) {ds : List Place} {f : Frame P} {rs : List Owned}
    (ends : Ends c f (.ret rs)) (paid : Paid prog r ds f.point) (due : ds ≠ []) : rs.length = ds.length := by
  obtain ⟨_, end_, fn, fd, at_, hf, count⟩ := paid due
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  rw [count]
  cases at_ with
  | @node fd' b i hf' hb hs hi =>
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rcases (h.ends f.act hf' hb hs hi).exec ran with ⟨site, x, callee, _, found, calls⟩ |
        ⟨_, _, _, _, _, _, eq, _⟩ | ⟨_, eq, len⟩ | other
    · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;>
        cases eq
    · cases eq
    · cases eq
      exact len
    · exact False.elim other.1
  | ended e =>
    rw [end_] at e
    cases e
  | @supplied fd' hf' hb host hs =>
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rcases ((h.supplied.2 fn fd hf' hb host).2 f.point f.act hs).exec ran with ⟨kind, _⟩ | ⟨_, eq, len⟩
    · exact False.elim kind
    · cases eq
      exact len

theorem Laid.paid_move [PointReading P] (h : Laid prog c r env) {to : Option Place} {fs gs : List (Frame P)} {md md' : Mode P}
    {new : ActId → Prop}
    (move : Move c new fs md gs md') (points : Chained prog r md fs) (old : HeadPaid prog r to md fs) :
    HeadPaid prog r to md' gs := by
  cases move with
  | still next _ _ =>
    cases fs with
    | nil => trivial
    | cons f fs => exact ⟨fun n e => old.1 n (next ▸ e), old.2⟩
  | leave next => exact headPaid_run ⟨old.1 _ next, old.2.2⟩
  | leaveNone => trivial
  | next ends mem => exact headPaid_run ⟨h.paid_on ends old.2.1 mem, old.2.2⟩
  | enter ends mem next _ _ place =>
    refine ⟨fun n e => ?_, ?_, old.2.2⟩
    · obtain rfl := Option.some.inj (next.symm.trans e)
      exact h.paid_on ends old.2.1 mem
    · rcases place with rfl | rfl
      · exact old.2.1
      · exact h.paid_on ends old.2.1 mem
  | call ends _ =>
    obtain ⟨fn, at_, _⟩ := points
    exact headPaid_run ⟨h.paid_call at_ ends, h.paid_on ends old.2.1 (List.mem_singleton.mpr rfl), old.2.2⟩
  | inOrder ends members =>
    exact headPaid_run (paid_members (fun g hg => (members g hg).2.1)
      ⟨h.paid_on ends old.2.1 (List.mem_singleton.mpr rfl), old.2.2⟩)
  | ret _ => exact headPaid_run old.2.2
  | tail ends _ => exact headPaid_run ⟨h.paid_tail ends old.2.1, old.2.2⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem paid_born (starts : StartsPaid c prog r) {fs : List (Frame P)} {md : Mode P}
    {y : Strand P} {new : ActId → Prop} (born : Born c new fs y) (points : Chained prog r md fs) :
    HeadPaid prog r y.resultTo y.mode y.frames := by
  obtain ⟨mode, f, rest, g, rfl, frames, _, _, how⟩ := born
  obtain ⟨fn, at_, _⟩ := points
  rw [mode, frames]
  rcases how with ⟨e, args, dest, next, walk, ends, rfl, to⟩ | ⟨_, _, _, _, _, to⟩
  · rw [to]
    exact headPaid_run ⟨starts f fn _ args dest next walk at_ ends, trivial⟩
  · rw [to]
    exact headPaid_run ⟨fun due => (due rfl).elim, trivial⟩

/-- In every execution each frame's destinations are paid. -/
theorem Laid.paid [PointReading P] (h : Laid prog c r env) (starts : StartsPaid c prog r) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : ∀ st ∈ m.strands, HeadPaid prog r st.resultTo st.mode st.frames := by
  refine reaches_invariant (fun m => ∀ st ∈ m.strands, HeadPaid prog r st.resultTo st.mode st.frames) ?_ ?_ reach
  · intro st mem
    obtain rfl := List.mem_singleton.mp mem
    exact headPaid_run ⟨fun due => (due rfl).elim, trivial⟩
  · intro m n src before old step y mem
    rcases step_moves step y mem with same | ⟨x, hx, ⟨move, to, _⟩ | born⟩
    · exact old y same
    · rw [to]
      exact h.paid_move move (h.chained before x hx) (old x hx)
    · exact paid_born starts born (h.chained before x hx)

end

end CallProof
end Kernel
