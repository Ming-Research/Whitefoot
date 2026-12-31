module

public import Whitefoot.ArgumentPaths
public import Whitefoot.CallProof.Points
public import Whitefoot.ConcurrencyProof.FrameReach

/-!
# How each activation of an execution began

Every activation but the entry's first is begun by one step of a running
frame (`BeginsAt`): at a call node by a call, a start or a self-tail transfer,
and at another node by an overlapped run. `Began` is the chain of these steps
from an activation back to the start, with the function each is of, and
`Laid.began` gives it for each running frame, along one execution (`RunTo`). An argument over activations is
an induction over `Began`; it needs no induction over steps of its own.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {T K C P : Type}

/-- The point a call or a start begins an activation at. -/
def entered : Control P → Option P
  | .call e _ _ _ => some e
  | .start e _ _ _ _ => some e
  | _ => none

section
variable [Code C P]

/-- The machines of an execution up to a turn reach each later one. -/
theorem _root_.Kernel.RunTo.reaches {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat}
    (h : RunTo c env ms p) {i j : Nat} (le : i ≤ j) (upto : j ≤ p) : Reaches c env (ms i) (ms j) := by
  induction le with
  | refl => exact .refl _
  | step _ ih =>
    obtain ⟨src, step⟩ := h.2 _ upto
    exact reaches_append (ih (Nat.le_of_succ_le upto)) (.step _ _ _ src step (.refl _))

theorem _root_.Kernel.RunTo.started {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat}
    (h : RunTo c env ms p) {i : Nat} (upto : i ≤ p) : Reaches c env (Machine.start c) (ms i) := by
  rw [← h.1]
  exact h.reaches (Nat.zero_le _) upto

theorem _root_.Kernel.RunTo.before {c : C} {env : Env} {ms : Nat → Machine P} {p q : Nat}
    (h : RunTo c env ms p) (le : q ≤ p) : RunTo c env ms q :=
  ⟨h.1, fun i lt => h.2 i (Nat.lt_of_lt_of_le lt le)⟩

/-- Activation `act`, of function `fn`, began before turn `n` of an execution:
it is the entry's first, or a step of a frame whose own activation began before
it began it, at a call node of a call of `fn`, or at another node of `fn`. -/
inductive BeganWith (target : P → CallSite → String) (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) :
    Nat → ActId → String → Prop
  | start {n : Nat} {fn : String} {f : Fn T K} {b : BodyView T} :
      AtNode prog r (Code.entry c : P) fn b.entry f b → BeganWith target prog r c env ms n (startFrame (P := P) c).act fn
  | call {j n : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} {gn : String} {k : Nat}
      {gf : Fn T K} {gb : BodyView T} {site : CallSite} :
      BeganWith target prog r c env ms j g.act gn → BeginsAt c env (ms j) s st g (ms (j + 1)) act →
      AtNode prog r g.point gn k gf gb → k ∈ reachableVertices gb → (gb.node k).callSite? = some site → j < n →
      BeganWith target prog r c env ms n act (target g.point site)
  | member {j n : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} {gn : String} {k : Nat}
      {gf : Fn T K} {gb : BodyView T} :
      BeganWith target prog r c env ms j g.act gn → BeginsAt c env (ms j) s st g (ms (j + 1)) act →
      AtNode prog r g.point gn k gf gb → k ∈ reachableVertices gb → (gb.node k).callSite? = none → j < n →
      BeganWith target prog r c env ms n act gn

/-- The direct specialization uses the name at the site itself. -/
abbrev Began (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) :=
  BeganWith (fun _ site => site.callee) prog r c env ms

variable {prog : Prog T K} {r : Realization T P} {c : C} {env : Env} {ms : Nat → Machine P}

theorem BeganWith.later {target : P → CallSite → String} {n n' : Nat} {act : ActId} {fn : String} (h : BeganWith target prog r c env ms n act fn)
    (le : n ≤ n') : BeganWith target prog r c env ms n' act fn := by
  cases h with
  | start at_ => exact .start at_
  | call before begins at_ reached site lt => exact .call before begins at_ reached site (Nat.lt_of_lt_of_le lt le)
  | member before begins at_ reached site lt => exact .member before begins at_ reached site (Nat.lt_of_lt_of_le lt le)

/-- A point is one of the function whose activation it is given for. -/
def Known (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat) (p : P)
    (act : ActId) : Prop :=
  ∃ fn, At prog r p fn ∧ Began prog r c env ms n act fn

/-- Each frame of a strand is at a point of its activation's function, and so
is where the first goes on. -/
def FramesKnown (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P) (n : Nat)
    (fs : List (Frame P)) (md : Mode P) : Prop :=
  (∀ g ∈ fs, Known prog r c env ms n g.point g.act) ∧
    ∀ p, next? md = some p → ∀ f rest, fs = f :: rest → Known prog r c env ms n p f.act

theorem Known.later {n n' : Nat} {p : P} {act : ActId} (h : Known prog r c env ms n p act)
    (le : n ≤ n') : Known prog r c env ms n' p act :=
  let ⟨fn, at_, began⟩ := h
  ⟨fn, at_, began.later le⟩

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env}

/-- A call or a start goes to the function its node calls. -/
theorem Laid.calls (h : Laid prog c r) {f : Frame P} {fn : String} {ctl : Control P} {e : P}
    (at_ : At prog r f.point fn) (ends : Ends c f ctl) (eq : entered ctl = some e) :
    ∃ k gf gb site, AtNode prog r f.point fn k gf gb ∧ k ∈ reachableVertices gb ∧
      (gb.node k).callSite? = some site ∧ At prog r e site.callee := by
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd b i hf hb hs hi =>
    rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, node, found, calls⟩ |
        ⟨site, x, e', args, rel, node, rfl, _⟩ | ⟨vs, rfl, _⟩ | ⟨other, _⟩
    · rcases calls with ⟨_, calls⟩ | ⟨host, e', args, entry, calls⟩
      · rcases calls with ⟨args, dest, writes, n, rfl⟩ | ⟨_, args, status, _, rfl⟩ <;> simp [entered] at eq
      · have same : e' = e := by
          rcases calls with ⟨_, dests, resume, rfl, _⟩ | ⟨_, dest, n, walk, rfl, _⟩ <;> exact Option.some.inj eq
        subst same
        exact ⟨i, fd, b, site, ⟨hs, hf, hb⟩, hi, by rw [node]; rfl, h.entry found host entry⟩
    · simp [entered] at eq
    · simp [entered] at eq
    · cases ctl <;> first
        | exact False.elim other
        | simp [entered] at eq
  | ended e' =>
    rw [(h.members.1 f.point fn e').2.2.2 f.act] at ran
    have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs ctl := ran
    cases ran
    simp [entered] at eq
  | @supplied fd hf hb host hs =>
    rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨kind, _, _⟩ | ⟨vs, rfl, _⟩
    · cases ctl <;> first
        | exact False.elim kind
        | simp [entered] at eq
    · simp [entered] at eq

/-- A self-tail transfer goes to its own function, at a call node of it. -/
theorem Laid.transfers (h : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    {f : Frame P} {fn : String} {e : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (at_ : At prog r f.point fn) (ends : Ends c f (.tail e args rel)) :
    ∃ k gf gb site, AtNode prog r f.point fn k gf gb ∧ k ∈ reachableVertices gb ∧
      (gb.node k).callSite? = some site ∧ At prog r e site.callee := by
  have goes := (h.goes at_ ends).tail e args rel rfl
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd b i hf hb hs hi =>
    rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, node, found, calls⟩ |
        ⟨site, facts, e', args', rel', node, eq, _⟩ | ⟨vs, eq, _⟩ | ⟨other, _⟩
    · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;>
        cases eq
    · have direct : facts.directSelf = true := by
        have ok := (h.node hf hb hi).2
        rw [node] at ok
        cases d : facts.directSelf with
        | true => rfl
        | false =>
          exfalso
          simp [nodeCheck, fn10Check, d] at ok
      rw [← self fn fd b i site facts hf hb node direct] at goes
      exact ⟨i, fd, b, site, ⟨hs, hf, hb⟩, hi, by rw [node]; rfl, goes⟩
    · cases eq
    · exact False.elim other
  | ended e' =>
    rw [(h.members.1 f.point fn e').2.2.2 f.act] at ran
    have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs (.tail e args rel) := ran
    cases ran
  | @supplied fd hf hb host hs =>
    rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨kind, _, _⟩ | ⟨vs, eq, _⟩
    · exact False.elim kind
    · cases eq

/-- An overlapped run starts its members at a node that calls nothing, each at
a point of its own function. -/
theorem Laid.overlaps (h : Laid prog c r) {f : Frame P} {fn : String} {members : List (P × List (String × Held))}
    {cells : List Cell} {next p : P} (at_ : At prog r f.point fn) (ends : Ends c f (.overlap members cells next))
    (mem : p ∈ members.map (·.1)) :
    ∃ k gf gb, AtNode prog r f.point fn k gf gb ∧ k ∈ reachableVertices gb ∧ (gb.node k).callSite? = none ∧
      At prog r p fn := by
  have goes := (h.goes at_ ends).member p mem
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  cases at_ with
  | @node fd b i hf hb hs hi =>
    rcases (h.ends f.act hf hb hs hi).exec ran with ⟨site, x, callee, node, found, calls⟩ |
        ⟨site, facts, e', args', rel', node, eq, _⟩ | ⟨vs, eq, _⟩ | ⟨_, calls⟩
    · rcases calls with ⟨_, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩⟩ | ⟨_, _, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;>
        cases eq
    · cases eq
    · cases eq
    · exact ⟨i, fd, b, ⟨hs, hf, hb⟩, hi, calls, goes⟩
  | ended e' =>
    rw [(h.members.1 f.point fn e').2.2.2 f.act] at ran
    have ran : (RowResult.ok s [] (.ret []) : RowResult P) = .ok s' evs (.overlap members cells next) := ran
    cases ran
  | @supplied fd hf hb host hs =>
    rcases ((h.supplied.2 fn fd hf hb host).2 f.point f.act hs).exec ran with ⟨_, none_, _⟩ | ⟨vs, eq, _⟩
    · have none_ : members.map (·.1) = [] := none_
      rw [none_] at mem
      cases mem
    · cases eq

variable {ms : Nat → Machine P} {n : Nat}

/-- The activations a step of frame `f` begins at a control are known. -/
theorem Laid.entered_known (h : Laid prog c r) {f : Frame P} {ctl : Control P} {e : P} {act : ActId} {s : StrandId}
    {x : Strand P} (known : Known prog r c env ms n f.point f.act) (ends : Ends c f ctl) (eq : entered ctl = some e)
    (begins : BeginsAt c env (ms n) s x f (ms (n + 1)) act) : Known prog r c env ms (n + 1) e act := by
  obtain ⟨fn, at_, began⟩ := known
  obtain ⟨k, gf, gb, site, node, reached, call, there⟩ := h.calls at_ ends eq
  exact ⟨site.callee, there, .call began begins node reached call (Nat.lt_succ_self _)⟩

theorem Laid.member_known (h : Laid prog c r) {f : Frame P} {members : List (P × List (String × Held))}
    {cells : List Cell} {next p : P} {act : ActId} {s : StrandId} {x : Strand P}
    (known : Known prog r c env ms n f.point f.act) (ends : Ends c f (.overlap members cells next))
    (mem : p ∈ members.map (·.1)) (begins : BeginsAt c env (ms n) s x f (ms (n + 1)) act) :
    Known prog r c env ms (n + 1) p act := by
  obtain ⟨fn, at_, began⟩ := known
  obtain ⟨k, gf, gb, node, reached, call, there⟩ := h.overlaps at_ ends mem
  exact ⟨fn, there, .member began begins node reached call (Nat.lt_succ_self _)⟩

/-- A frame that goes on stays in its activation's function. -/
theorem Laid.goes_known (h : Laid prog c r) {f : Frame P} {ctl : Control P} {p : P}
    (known : Known prog r c env ms n f.point f.act) (ends : Ends c f ctl) (mem : p ∈ ctl.continuations) :
    Known prog r c env ms n p f.act := by
  obtain ⟨fn, at_, began⟩ := known
  exact ⟨fn, (h.goes at_ ends).on p mem, began⟩

/-- The points a control begins activations at. -/
inductive Enters : Control P → P → Prop
  | call {e r : P} {args : List (String × Held)} {dests : List Place} : Enters (.call e args dests r) e
  | start {e n : P} {args : List (String × Held)} {dest : Option Place}
      {walk : Option (Owned → List ObjId)} :
      Enters (.start e args dest n walk) e
  | tail {e : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} : Enters (.tail e args rel) e
  | member {e n : P} {members : List (P × List (String × Held))} {cells : List Cell} :
      e ∈ members.map (·.1) → Enters (.overlap members cells n) e

/-- What every row keeps of the point an activation stands at: at the entry, at
each point the activation goes on at, and at each point it begins another. -/
structure Carried (c : C) (env : Env) (ms : Nat → Machine P) (p : Nat) (H : Nat → P → ActId → Prop) :
    Prop where
  later : ∀ {n n' : Nat} {q : P} {a : ActId}, n ≤ n' → H n q a → H n' q a
  start : H 0 (Code.entry c) (startFrame (P := P) c).act
  goes : ∀ {n : Nat} {f : Frame P} {ctl : Control P} {q : P}, n < p → H n f.point f.act → Ends c f ctl →
    q ∈ ctl.continuations → H n q f.act
  enters : ∀ {n : Nat} {f : Frame P} {ctl : Control P} {e : P} {act : ActId} {s : StrandId} {x : Strand P}, n < p →
    H n f.point f.act → Ends c f ctl → Enters ctl e → BeginsAt c env (ms n) s x f (ms (n + 1)) act → H (n + 1) e act

/-- `H` holds of each frame of a strand, and of where the first goes on. -/
def FramesHold (H : P → ActId → Prop) (fs : List (Frame P)) (md : Mode P) : Prop :=
  (∀ g ∈ fs, H g.point g.act) ∧ ∀ q, next? md = some q → ∀ f rest, fs = f :: rest → H q f.act

section
omit [DecidableEq T] [TypeSys T] [ContractReads K]
variable {H : Nat → P → ActId → Prop} {p : Nat}

private theorem Carried.move (keeps : Carried c env ms p H) (lt : n < p) {new : ActId → Prop} {fs gs : List (Frame P)}
    {md md' : Mode P} (move : Move c new fs md gs md') (old : FramesHold (H n) fs md)
    (begins : ∀ f rest act, fs = f :: rest → new act → (∃ g ∈ gs, g.act = act) →
      ∃ s x, BeginsAt c env (ms n) s x f (ms (n + 1)) act) : FramesHold (H (n + 1)) gs md' := by
  obtain ⟨frames, next⟩ := old
  have path : n ≤ n + 1 := Nat.le_succ _
  have run : ∀ {gs : List (Frame P)}, (∀ g ∈ gs, H (n + 1) g.point g.act) → FramesHold (H (n + 1)) gs .run :=
    fun all => ⟨all, fun _ e => by cases e⟩
  have rest : ∀ {f : Frame P} {fs' : List (Frame P)}, fs = f :: fs' → ∀ g ∈ fs', H (n + 1) g.point g.act :=
    fun e g hg => keeps.later path (frames g (by rw [e]; exact List.mem_cons_of_mem _ hg))
  have head : ∀ {f : Frame P} {fs' : List (Frame P)}, fs = f :: fs' → H n f.point f.act :=
    fun e => frames _ (by rw [e]; exact List.mem_cons_self)
  cases move with
  | still same _ _ => exact ⟨fun g hg => keeps.later path (frames g hg), fun p e f rest eq =>
      keeps.later path (next p (same.symm.trans e) f rest eq)⟩
  | leave to =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · have on := keeps.later path (next _ to _ _ rfl)
      exact on
    · exact rest rfl g hg
  | leaveNone => exact run fun _ hg => by cases hg
  | next ends mem =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · have on := keeps.later path (keeps.goes lt (head rfl) ends mem)
      exact on
    · exact rest rfl g hg
  | enter ends mem to _ _ place =>
    refine ⟨fun g hg => ?_, fun p e f' rest' eq => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · rcases place with rfl | rfl
        · have on := keeps.later path (head rfl)
          exact on
        · have on := keeps.later path (keeps.goes lt (head rfl) ends mem)
          exact on
      · exact rest rfl g hg
    · obtain rfl := Option.some.inj (to.symm.trans e)
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have on := keeps.later path (keeps.goes lt (head rfl) ends mem)
      exact on
  | call ends opened =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨_, List.mem_cons_self, rfl⟩
      exact keeps.enters lt (head rfl) ends .call b
    · rcases List.mem_cons.mp hg with rfl | hg
      · have on := keeps.later path (keeps.goes lt (head rfl) ends (List.mem_singleton.mpr rfl))
        exact on
      · exact rest rfl g hg
  | inOrder ends points =>
    refine run fun g hg => ?_
    rcases List.mem_append.mp hg with new | hg
    · obtain ⟨mem, _, opened, _⟩ := points g new
      obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨g, List.mem_append_left _ new, rfl⟩
      exact keeps.enters lt (head rfl) ends (.member mem) b
    · rcases List.mem_cons.mp hg with rfl | hg
      · have on := keeps.later path (keeps.goes lt (head rfl) ends (List.mem_singleton.mpr rfl))
        exact on
      · exact rest rfl g hg
  | ret _ => exact run (rest rfl)
  | tail ends opened =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨_, List.mem_cons_self, rfl⟩
      exact keeps.enters lt (head rfl) ends .tail b
    · exact rest rfl g hg

/-- What the rows keep holds of every frame of an execution, one that waits
or stands below another included. -/
theorem Carried.frames (keeps : Carried c env ms p H) (run : RunTo c env ms p) :
    ∀ n, n ≤ p → ∀ st ∈ (ms n).strands, FramesHold (H n) st.frames st.mode := by
  intro n
  induction n with
  | zero =>
    intro _ st mem
    rw [run.1] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun g hg => ?_, fun _ e => by cases e⟩
    obtain rfl := List.mem_singleton.mp hg
    exact keeps.start
  | succ n ih =>
    intro upto y mem
    have old := ih (Nat.le_of_succ_le upto)
    have reach := run.started (Nat.le_of_succ_le upto)
    obtain ⟨src, step⟩ := run.2 n upto
    -- A step that begins an activation is one of a running frame.
    have begins : ∀ {x : Strand P} {f : Frame P} {rest : List (Frame P)} {act : ActId}, x.frames = f :: rest →
        Opens (ms n) src x act → (∃ g ∈ y.frames, g.act = act) →
        ∃ s, BeginsAt c env (ms n) s x f (ms (n + 1)) act := by
      rintro x f rest act frames ⟨fresh, live, owes, run, s, rfl, here⟩ ⟨g, hg, e⟩
      refine ⟨s, ⟨reach, live, here, owes, run, rest, frames⟩, step, fun z hz k hk same => fresh ?_,
        ⟨y, mem, g, hg, e⟩⟩
      rw [← same]
      exact (FrameReach.struct_reaches reach).allocated hz
        (List.mem_append_left _ (List.mem_map.mpr ⟨FrameReach.key k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩))
    rcases step_moves step y mem with same | ⟨x, hx, ⟨move, _⟩ | born⟩
    · obtain ⟨frames, next⟩ := old y same
      exact ⟨fun g hg => keeps.later (Nat.le_succ _) (frames g hg),
        fun p e f rest eq => keeps.later (Nat.le_succ _) (next p e f rest eq)⟩
    · refine keeps.move upto move (old x hx) fun f rest act eq opened held => ?_
      obtain ⟨s, b⟩ := begins eq opened held
      exact ⟨s, x, b⟩
    · obtain ⟨mode, f, rest, g, eq, frames, _, opened, how⟩ := born
      obtain ⟨s, b⟩ := begins eq opened ⟨g, by rw [frames]; exact List.mem_cons_self, rfl⟩
      have known := (old x hx).1 f (by rw [eq]; exact List.mem_cons_self)
      rw [mode, frames]
      refine ⟨fun g' hg' => ?_, fun _ e => by cases e⟩
      obtain rfl := List.mem_singleton.mp hg'
      rcases how with ⟨e, args, dest, next, walk, ends, rfl, _⟩ | ⟨members, cells, next, ends, at_, _⟩
      · exact keeps.enters upto known ends .start b
      · exact keeps.enters upto known ends (.member at_) b

end

/-- In every execution of an accepted program's code, each frame is at a point
of the function its activation is of, and that activation began by a chain of
steps from the start. -/
theorem Laid.frames_known (h : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    {p : Nat} (run : RunTo c env ms p) :
    ∀ n, n ≤ p → ∀ st ∈ (ms n).strands, FramesKnown prog r c env ms n st.frames st.mode := by
  refine Carried.frames (H := fun n => Known prog r c env ms n) ⟨fun le known => known.later le, ?_,
    fun _ known ends mem => h.goes_known known ends mem, ?_⟩ run
  · obtain ⟨fn, f, b, hf, hb, _, site⟩ := h.structural.1
    exact ⟨fn, .node hf hb site (entry_reachable b), .start ⟨site, hf, hb⟩⟩
  · intro n f ctl e act s x _ known ends enters begins
    cases enters with
    | call => exact h.entered_known known ends rfl begins
    | start => exact h.entered_known known ends rfl begins
    | member mem => exact h.member_known known ends mem begins
    | tail =>
      obtain ⟨fn, at_, began⟩ := known
      obtain ⟨k, gf, gb, site, node, reached, call, there⟩ := h.transfers self at_ ends
      exact ⟨site.callee, there, .call began begins node reached call (Nat.lt_succ_self _)⟩

/-- The chain from a running frame at a node back to the start. -/
theorem Laid.began (h : Laid prog c r)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    {n : Nat} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} (upto : RunTo c env ms n)
    (run : RunningFrame c env (ms n) s st fr) (site : r.site fr.point = some (fn, i)) :
    Began prog r c env ms n fr.act fn ∧ ∃ f b, AtNode prog r fr.point fn i f b ∧ i ∈ reachableVertices b := by
  obtain ⟨_, _, here, _, _, rest, frames⟩ := run
  obtain ⟨gn, at_, began⟩ := (h.frames_known self upto n (Nat.le_refl _) st (List.mem_of_find?_eq_some here)).1 fr
    (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨rfl, f, b, hf, hb, reached⟩ := h.at_site at_ site
  exact ⟨began, f, b, ⟨site, hf, hb⟩, reached⟩

end

end CallProof
end Kernel
