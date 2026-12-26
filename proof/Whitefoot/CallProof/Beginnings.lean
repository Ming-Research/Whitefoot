import Whitefoot.ArgumentPaths
import Whitefoot.CallProof.Points
import Whitefoot.ConcurrencyProof.FrameReach

/-!
# How each activation of an execution began

Every activation but the entry's first is begun by one step of a running
frame (`BeginsAt`): at a call node by a call, a start or a self-tail transfer,
and at another node by an overlapped run. `Began` is the chain of these steps
from an activation back to the start, with the function each is of, and
`Laid.began` gives it for each running frame. An argument over activations is
an induction over `Began`; it needs no induction over steps of its own.
-/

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

/-- Activation `act`, of function `fn`, began before machine `m`: it is the
entry's first, or a step of a frame whose own activation began before it began
it, at a call node of a call of `fn`, or at another node of `fn`. -/
inductive Began (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) : Machine P → ActId → String → Prop
  | start {m : Machine P} {fn : String} {f : Fn T K} {b : BodyView T} :
      AtNode prog r (Code.entry c : P) fn b.entry f b → Reaches c env (Machine.start c) m →
      Began prog r c env m (startFrame (P := P) c).act fn
  | call {m₀ m₁ m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} {gn : String} {k : Nat}
      {gf : Fn T K} {gb : BodyView T} {site : CallSite} :
      Began prog r c env m₀ g.act gn → BeginsAt c env m₀ s st g m₁ act → AtNode prog r g.point gn k gf gb →
      k ∈ reachableVertices gb → (gb.node k).callSite? = some site → Reaches c env m₁ m →
      Began prog r c env m act site.callee
  | member {m₀ m₁ m : Machine P} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId} {gn : String} {k : Nat}
      {gf : Fn T K} {gb : BodyView T} :
      Began prog r c env m₀ g.act gn → BeginsAt c env m₀ s st g m₁ act → AtNode prog r g.point gn k gf gb →
      k ∈ reachableVertices gb → (gb.node k).callSite? = none → Reaches c env m₁ m →
      Began prog r c env m act gn

variable {prog : Prog T K} {r : Realization T P} {c : C} {env : Env}

theorem Began.later {m n : Machine P} {act : ActId} {fn : String} (h : Began prog r c env m act fn)
    (path : Reaches c env m n) : Began prog r c env n act fn := by
  cases h with
  | start at_ reach => exact .start at_ (reaches_append reach path)
  | call before begins at_ reached site after => exact .call before begins at_ reached site (reaches_append after path)
  | member before begins at_ reached site after =>
    exact .member before begins at_ reached site (reaches_append after path)

/-- A point is one of the function whose activation it is given for. -/
def Known (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (m : Machine P) (p : P) (act : ActId) : Prop :=
  ∃ fn, At prog r p fn ∧ Began prog r c env m act fn

/-- Each frame of a strand is at a point of its activation's function, and so
is where the first goes on. -/
def FramesKnown (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (m : Machine P) (fs : List (Frame P))
    (md : Mode P) : Prop :=
  (∀ g ∈ fs, Known prog r c env m g.point g.act) ∧
    ∀ p, next? md = some p → ∀ f rest, fs = f :: rest → Known prog r c env m p f.act

theorem Known.later {m n : Machine P} {p : P} {act : ActId} (h : Known prog r c env m p act)
    (path : Reaches c env m n) : Known prog r c env n p act :=
  let ⟨fn, at_, began⟩ := h
  ⟨fn, at_, began.later path⟩

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env}

/-- A call or a start goes to the function its node calls. -/
theorem Laid.calls (h : Laid prog c r env) {f : Frame P} {fn : String} {ctl : Control P} {e : P}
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
theorem Laid.transfers (h : Laid prog c r env)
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
theorem Laid.overlaps (h : Laid prog c r env) {f : Frame P} {fn : String} {members : List (P × List (String × Held))}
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

variable {a n : Machine P}

/-- The activations a step of frame `f` begins at a control are known. -/
theorem Laid.entered_known (h : Laid prog c r env) {f : Frame P} {ctl : Control P} {e : P} {act : ActId} {s : StrandId}
    {x : Strand P} (known : Known prog r c env a f.point f.act) (ends : Ends c f ctl) (eq : entered ctl = some e)
    (begins : BeginsAt c env a s x f n act) : Known prog r c env n e act := by
  obtain ⟨fn, at_, began⟩ := known
  obtain ⟨k, gf, gb, site, node, reached, call, there⟩ := h.calls at_ ends eq
  exact ⟨site.callee, there, .call began begins node reached call (.refl _)⟩

theorem Laid.member_known (h : Laid prog c r env) {f : Frame P} {members : List (P × List (String × Held))}
    {cells : List Cell} {next p : P} {act : ActId} {s : StrandId} {x : Strand P}
    (known : Known prog r c env a f.point f.act) (ends : Ends c f (.overlap members cells next))
    (mem : p ∈ members.map (·.1)) (begins : BeginsAt c env a s x f n act) : Known prog r c env n p act := by
  obtain ⟨fn, at_, began⟩ := known
  obtain ⟨k, gf, gb, node, reached, call, there⟩ := h.overlaps at_ ends mem
  exact ⟨fn, there, .member began begins node reached call (.refl _)⟩

/-- A frame that goes on stays in its activation's function. -/
theorem Laid.goes_known (h : Laid prog c r env) {f : Frame P} {ctl : Control P} {p : P}
    (known : Known prog r c env a f.point f.act) (ends : Ends c f ctl) (mem : p ∈ ctl.continuations) :
    Known prog r c env a p f.act := by
  obtain ⟨fn, at_, began⟩ := known
  exact ⟨fn, (h.goes at_ ends).on p mem, began⟩

theorem Laid.move_known (h : Laid prog c r env)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    (path : Reaches c env a n) {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
    (move : Move c new fs md gs md') (old : FramesKnown prog r c env a fs md)
    (begins : ∀ f rest act, fs = f :: rest → new act → (∃ g ∈ gs, g.act = act) → ∃ s x, BeginsAt c env a s x f n act) :
    FramesKnown prog r c env n gs md' := by
  obtain ⟨frames, next⟩ := old
  have run : ∀ {gs : List (Frame P)}, (∀ g ∈ gs, Known prog r c env n g.point g.act) →
      FramesKnown prog r c env n gs .run := fun all => ⟨all, fun _ e => by cases e⟩
  have rest : ∀ {f : Frame P} {fs' : List (Frame P)}, fs = f :: fs' → ∀ g ∈ fs', Known prog r c env n g.point g.act :=
    fun e g hg => (frames g (by rw [e]; exact List.mem_cons_of_mem _ hg)).later path
  have head : ∀ {f : Frame P} {fs' : List (Frame P)}, fs = f :: fs' → Known prog r c env a f.point f.act :=
    fun e => frames _ (by rw [e]; exact List.mem_cons_self)
  cases move with
  | still same _ => exact ⟨fun g hg => (frames g hg).later path, fun p e f rest eq =>
      (next p (same.symm.trans e) f rest eq).later path⟩
  | leave to =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (next _ to _ _ rfl).later path
    · exact rest rfl g hg
  | leaveNone => exact run fun _ hg => by cases hg
  | next ends mem =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (h.goes_known (head rfl) ends mem).later path
    · exact rest rfl g hg
  | enter ends mem to _ place =>
    refine ⟨fun g hg => ?_, fun p e f' rest' eq => ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · rcases place with rfl | rfl
        · exact (head rfl).later path
        · exact (h.goes_known (head rfl) ends mem).later path
      · exact rest rfl g hg
    · obtain rfl := Option.some.inj (to.symm.trans e)
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact (h.goes_known (head rfl) ends mem).later path
  | call ends opened =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨_, List.mem_cons_self, rfl⟩
      exact h.entered_known (head rfl) ends rfl b
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact (h.goes_known (head rfl) ends (List.mem_singleton.mpr rfl)).later path
      · exact rest rfl g hg
  | inOrder ends points =>
    refine run fun g hg => ?_
    rcases List.mem_append.mp hg with new | hg
    · obtain ⟨mem, _, opened⟩ := points g new
      obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨g, List.mem_append_left _ new, rfl⟩
      exact h.member_known (head rfl) ends mem b
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact (h.goes_known (head rfl) ends (List.mem_singleton.mpr rfl)).later path
      · exact rest rfl g hg
  | ret _ => exact run (rest rfl)
  | tail ends opened =>
    refine run fun g hg => ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨s, x, b⟩ := begins _ _ _ rfl opened ⟨_, List.mem_cons_self, rfl⟩
      obtain ⟨fn, at_, began⟩ := head rfl
      obtain ⟨k, gf, gb, site, node, reached, call, there⟩ := h.transfers self at_ ends
      exact ⟨site.callee, there, .call began b node reached call (.refl _)⟩
    · exact rest rfl g hg

/-- In every execution of an accepted program's code, each frame is at a point
of the function its activation is of, and that activation began by a chain of
steps from the start. -/
theorem Laid.frames_known (h : Laid prog c r env)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ st ∈ m.strands, FramesKnown prog r c env m st.frames st.mode := by
  refine reaches_invariant (fun m => ∀ st ∈ m.strands, FramesKnown prog r c env m st.frames st.mode) ?_ ?_ reach
  · intro st mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨fn, f, b, hf, hb, _, site⟩ := h.structural.1
    refine ⟨fun g hg => ?_, fun _ e => by cases e⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨fn, .node hf hb site (entry_reachable b), .start ⟨site, hf, hb⟩ (.refl _)⟩
  · intro m n src reach old step y mem
    have path : Reaches c env m n := .step _ _ _ src step (.refl _)
    -- A step that begins an activation is one of a running frame.
    have begins : ∀ {x : Strand P} {f : Frame P} {rest : List (Frame P)} {act : ActId}, x.frames = f :: rest →
        Opens m src x act → (∃ g ∈ y.frames, g.act = act) → ∃ s, BeginsAt c env m s x f n act := by
      rintro x f rest act frames ⟨fresh, live, owes, run, s, rfl, here⟩ ⟨g, hg, e⟩
      refine ⟨s, ⟨reach, live, here, owes, run, rest, frames⟩, step, fun z hz k hk same => fresh ?_,
        ⟨y, mem, g, hg, e⟩⟩
      rw [← same]
      exact (FrameReach.struct_reaches reach).allocated hz
        (List.mem_append_left _ (List.mem_map.mpr ⟨FrameReach.key k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩))
    rcases step_moves step y mem with same | ⟨x, hx, ⟨move, _⟩ | born⟩
    · obtain ⟨frames, next⟩ := old y same
      exact ⟨fun g hg => (frames g hg).later path, fun p e f rest eq => (next p e f rest eq).later path⟩
    · refine h.move_known self path move (old x hx) fun f rest act eq opened held => ?_
      obtain ⟨s, b⟩ := begins eq opened held
      exact ⟨s, x, b⟩
    · obtain ⟨mode, f, rest, g, eq, frames, _, opened, how⟩ := born
      obtain ⟨s, b⟩ := begins eq opened ⟨g, by rw [frames]; exact List.mem_cons_self, rfl⟩
      have known := (old x hx).1 f (by rw [eq]; exact List.mem_cons_self)
      rw [mode, frames]
      refine ⟨fun g' hg' => ?_, fun _ e => by cases e⟩
      obtain rfl := List.mem_singleton.mp hg'
      rcases how with ⟨e, args, dest, next, walk, ends, rfl, _⟩ | ⟨members, cells, next, ends, at_, _⟩
      · exact h.entered_known known ends rfl b
      · exact h.member_known known ends at_ b

/-- The chain from a running frame at a node back to the start. -/
theorem Laid.began (h : Laid prog c r env)
    (self : ∀ gn g gb k site facts, prog.fn? gn = some g → g.body = some gb → gb.node k = .tail site facts →
      facts.directSelf = true → site.callee = gn)
    {m : Machine P} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    (run : RunningFrame c env m s st fr) (site : r.site fr.point = some (fn, i)) :
    Began prog r c env m fr.act fn ∧ ∃ f b, AtNode prog r fr.point fn i f b ∧ i ∈ reachableVertices b := by
  obtain ⟨reach, _, here, _, _, rest, frames⟩ := run
  obtain ⟨gn, at_, began⟩ := (h.frames_known self reach st (List.mem_of_find?_eq_some here)).1 fr
    (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨rfl, f, b, hf, hb, reached⟩ := h.at_site at_ site
  exact ⟨began, f, b, ⟨site, hf, hb⟩, reached⟩

end

end CallProof
end Kernel
