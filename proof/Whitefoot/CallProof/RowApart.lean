module

public import Whitefoot.CallProof.Beginnings
public import Whitefoot.CallProof.Covers
public import Whitefoot.CallProof.FrameHomes

/-!
# A row's answers are true at each running frame [EFF-5, STATE-6]

`rowApartSound` proves `RowApartSound` by an induction over how the frame's
activation began (`Began`). `Setting.apart` is its claim: the covers of the
activation's function are apart in the store in question (`CoversApart`), with
the references the activation was passed read as they were, for the parameters
whose arguments are kept (`ParamKept`). What the callee's row names is passed
storage the caller's row names, or the caller's own (`kept_passed`). The caller's
judgment gives it at a call node (`Linked.coversApart`), the starter's covers
at an overlapped run's member (`covers_transfer`), and the judgment of the
call that starts the execution at the entry (`entry_apart`).

Each frame's covers are read under the names of its code (`FrameNaming`). Two
frames of one step then differ by an exchange of names: a call's callee names
its own bindings alone, so what it was passed is read in the caller's names
(`linked_at`), and a member and its starter read what their function was passed
from one activation (`arguments_meet`).
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

variable {T K C P : Type}

theorem roots_imp {x : Sel} {A B : Root → Prop} (h : x.RootsIn A) (imp : ∀ R, A R → B R) : x.RootsIn B :=
  ⟨fun p hp => imp _ (h.1 p hp), fun b hb => imp _ (h.2 b hb)⟩

theorem argument_mem {callee : Boundary T K} {args : List CallArg} {x : String} {a : CallArg}
    (h : callee.argument args x = some a) : a ∈ args := by
  unfold Boundary.argument at h
  obtain ⟨i, _, supplied⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_getElem? supplied

/-- A call node's call passes no constant to a parameter its callee writes. -/
theorem constArgs_site {prog : Prog T K} (h : ConstArgsUnwritten prog) {fn : String} {f : Fn T K} {b : BodyView T}
    {k : Nat} {site : CallSite} (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (node : (b.node k).callSite? = some site) : constArgsOk prog site = true := by
  have body := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
  rw [hb] at body
  have at_ := List.all_eq_true.mp body _ (call_node_mem node)
  cases e : b.node k with
  | call site' _ =>
    rw [e] at node at_
    cases node
    exact at_
  | tail site' _ =>
    rw [e] at node at_
    cases node
    exact at_
  | _ =>
    rw [e] at node
    cases node

section
variable [Code C P] {c : C} {env : Env}

/-- What a step begins from an activation in use later keeps the one it began
from in use. -/
theorem InUse.before {ms : Nat → Machine P} {p j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {next : ActId}
    (used : InUse c env ms p next) (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) next) (lt : j < p) :
    InUse c env ms p g.act := by
  obtain ⟨y, hy, h, hh, from_⟩ := used
  refine ⟨y, hy, h, hh, ?_⟩
  generalize h.act = last at from_ ⊢
  induction from_ with
  | self => exact .step .self begins lt
  | step _ begins' lt' ih => exact .step ih begins' lt'

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat}

variable [FrameNaming P]

/-- The activation began on an edge of this very sequence. -/
def PositionsOn (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (n : Nat) : Prop :=
  CoverPositionsFrom c env prog r (ms n) fun u v => ∃ j < n, u = ms j ∧ v = ms (j + 1)

theorem positionsOn {n : Nat} (run : RunTo c env ms p) (le : n ≤ p)
    (all : CoverPositionsKeptAt c env prog r (ms n)) : PositionsOn c env prog r ms n := by
  intro s st fr fn i f b running at'
  obtain ⟨calls, members, entry⟩ := all s st fr fn i f b running at'
  refine ⟨?_, ?_, entry⟩
  · rintro u t x g v gn k gf gb site ch w cv q y ts l us begins ⟨j,lt,rfl,rfl⟩
    exact calls _ t x g _ gn k gf gb site ch w cv q y ts l us begins (run.reaches lt le)
  · rintro u t x g v k w cv y ts us begins ⟨j,lt,rfl,rfl⟩
    exact members _ t x g _ k w cv y ts us begins (run.reaches lt le)

theorem judgmentsOn (run : RunTo c env ms p)
    (answers : ∀ n src n', stepAt c env n src = some n' → Reaches c env n' (ms p) →
      CallsJudgedTrulyAt c env prog r n) (j : Nat) (lt : j < p) : CallsJudgedTrulyAt c env prog r (ms j) := by
  obtain ⟨src, step⟩ := run.2 j lt
  exact answers _ src _ step (run.reaches lt (Nat.le_refl _))

/-- The premises of `RowApartSound` at turn `p` of an execution that call `e`
starts. -/
structure Setting (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (e : EntryCall T) (ms : Nat → Machine P)
    (p : Nat) : Prop where
  run : RunTo c env ms p
  laid : Laid prog c r
  consts : ConstArgsUnwritten prog
  paths : PathsResolveByStep prog r
  cells : ∀ fn i, LawfulCells (r.states fn i).tc
  kept : ∀ n, n ≤ p →
    PositionsOn c env prog r ms n ∧ ParametersMissOpenedStatesAt c env prog r (ms n) ∧ OpenedStatesApartAt c env r (ms n)
  answers : ∀ n, n < p → CallsJudgedTrulyAt c env prog r (ms n)
  made : EntryCallMade c prog r e
  passed : ArgumentsStillSelectAt c env prog r e ms p
  names : NamesAlong prog r c env ms p

omit [Code C P] [FrameNaming P] in
/-- The paths a function's covers resolve to at two of its nodes. -/
theorem covers_alike (paths : PathsResolveByStep prog r) {fn : String} {f : Fn T K} {b : BodyView T} {i j : Nat}
    {w : Bool} {cv : CodePath} {x : String} {ts : List (StepR T)} (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (hi : i ∈ reachableVertices b) (hj : j ∈ reachableVertices b) (mem : (w, cv) ∈ comparedCovers f.boundary)
    (root : cv.root = .refParam x) (res : (r.states fn i).resolve cv = some (.path ⟨.refParam x, ts⟩)) :
    ∃ us, (r.states fn j).resolve cv = some (.path ⟨.refParam x, us⟩) ∧ SameShapes ts us := by
  obtain ⟨ts', eq, all⟩ := paths.own fn f b i w cv x _ hf hb hi mem root res
  cases eq
  exact all j hj

omit [DecidableEq T] [Code C P] in
/-- Referents that are the same select the same in the two stores that recall
them. -/
theorem same_referents {self : Boundary T K} {now later before : Store} {act first : ActId}
    (same : SameReferents self now later act before first) :
    ∀ w cv x u, (w, cv) ∈ comparedCovers self → cv.root = .refParam x →
      rootSel (later.recall now act) act (.refParam x) = some u →
      rootSel (before.recall now first) first (.refParam x) = some u ∧
        u.RootsIn fun R => (later.recall now act).root? R = (before.recall now first).root? R := by
  intro w cv x u mem root hu
  rw [rootSel_recall] at hu
  obtain ⟨hu', roots⟩ := same w cv x u mem root hu
  refine ⟨by rw [rootSel_recall]; exact hu', roots_imp roots fun R miss => ?_⟩
  rw [recall_other miss.1, recall_other miss.2]

/-- A parameter whose argument is kept was passed a path that starts at a
parameter of the caller's whose argument is kept, or at no parameter. -/
theorem Setting.kept_passed {e : EntryCall T} (H : Setting prog c r env e ms p) {g : Frame P} {gn : String} {k : Nat}
    {gf f : Fn T K} {gb : BodyView T} {site : CallSite} {m : Machine P} (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = some site) (called : prog.fn? site.callee = some f) {x a : String}
    {paths : List CodePath} {q : CodePath} (arg : f.boundary.argument site.args x = some (.ref paths)) (mem : q ∈ paths)
    (root : q.root = .refParam a) (kept : ParamKept m f.boundary x) : ParamKept m gf.boundary a :=
  kept.imp_left (caller_names (boundary_of called) (accepted_row H.laid.accepted at₀.fn at₀.body) node arg mem root)

/-- An activation in use that a call began, at a turn at which its frame runs,
is linked to the call in the store of turn `p`, under the caller's names. The
callee's own are not among them. -/
theorem linked_at (paths : PathsResolveByStep prog r) (names : NamesAlong prog r c env ms p) (turns : RunTo c env ms p)
    {j n : Nat} {s₀ s : StrandId}
    {st₀ st : Strand P} {g fr : Frame P} {gn : String} {k i : Nat} {gf f : Fn T K} {gb b : BodyView T}
    {site : CallSite} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act)
    (at₀ : AtNode prog r g.point gn k gf gb) (reached₀ : k ∈ reachableVertices gb)
    (node : (gb.node k).callSite? = some site) (after : j < n) (path : n ≤ p)
    (kept : PositionsOn c env prog r ms n)
    (passed : ActivationKeepsArguments c env prog r ms p fr.act)
    (run : RunningFrame c env (ms n) s st fr) (at' : AtNode prog r fr.point site.callee i f b)
    (reached : i ∈ reachableVertices b) :
    heldWellFormed (g.recalled (ms j).store (ms p).store) g.act = true ∧ ∃ ch,
      Linked (ParamKept (ms p) f.boundary) (r.states gn k) (r.val (ms j) g) (g.recalled (ms j).store (ms p).store) g.act
        (g.seenTargets (r.targets (ms j) g)) f.boundary site.args (r.states site.callee i) (r.val (ms n) fr)
        ((fr.recalled (ms n).store (ms p).store).renamed g.rooted) fr.act ch := by
  obtain ⟨held, ch, named, through⟩ :=
    (passed n s st fr site.callee i f b path run rfl at').1 j s₀ st₀ g gn k gf gb site begins after at₀
      node rfl
  have chosen : ∀ y paths, f.boundary.argument site.args y = some (.ref paths) → ch y ∈ paths :=
    fun y paths arg => (named y paths arg).1
  have own : ∀ y, fr.home y = fr.act := names.called turns path run begins after at₀ node
  have plain : fr.recalled (ms n).store (ms p).store = (ms n).store.recall (ms p).store fr.act :=
    Frame.recalled_plain own _ _
  -- A root neither frame reads in its earlier store holds the same under the caller's names.
  have meet : ∀ R, (ms n).store.recalls (ms p).store fr.act R = false → g.recalls (ms j).store (ms p).store R = false →
      ((fr.recalled (ms n).store (ms p).store).renamed g.rooted).root? (g.rooted R) =
        (g.recalled (ms j).store (ms p).store).root? (g.rooted R) := by
    intro R one two
    have left : ((fr.recalled (ms n).store (ms p).store).renamed g.rooted).root? (g.rooted R) =
        ((ms p).store.root? R).map (Held.renamed g.rooted) := by
      rw [plain, Store.root?_renamed g.naming.inj, recall_other one]
    exact left.trans ((recall_other two).trans (g.view_root _ R)).symm
  have frozen : ∀ o, ((fr.recalled (ms n).store (ms p).store).renamed g.rooted).root? (.frozen o) =
      (g.recalled (ms j).store (ms p).store).root? (.frozen o) := by
    intro o
    have same := meet (.frozen o) rfl (by
      show (g.view (ms j).store).recalls (g.view (ms p).store) g.act (g.rooted (.frozen o)) = false
      rw [g.rooted_frozen]
      rfl)
    rwa [g.rooted_frozen] at same
  refine ⟨held, ch, paths.cells _ _ _ _, chosen, ?_, ?_, closed_of_frozen frozen⟩
  · intro w cv x u mem root hu
    rw [plain, g.naming.param x (names.rooted_next turns begins (Nat.lt_of_lt_of_le after path) (entryName x)),
      rootSel_recall] at hu
    obtain ⟨u, was, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨arg, roots, selected⟩ := through w cv x u mem root was
    refine ⟨arg, roots_renamed roots fun R miss => meet R miss.1 miss.2, fun ok => ?_⟩
    · obtain ⟨l, u', res, stands, target, sel, pre⟩ := selected ok
      exact ⟨l, u', res, stands, target, sel, by rw [← g.seen_eq]; exact pre⟩
  · intro w cv q x ts l' compared mem root res hq
    obtain ⟨l, us, hl, eq, shapes⟩ := paths.call gn gf gb k site f b i ch w cv q x ts l' at₀.fn at₀.body
      reached₀ node at'.fn at'.body reached compared root chosen res hq
    subst eq
    refine ⟨(deref_of (p := ⟨.refParam x, ts⟩)).mp (paths.resolved _ _ _ _ res), l, us, hl, rfl, shapes, ?_⟩
    exact (kept s st fr site.callee i f b run at').1 _ s₀ st₀ g _ gn k gf gb site ch w cv q x ts l
      us begins ⟨j, after, rfl, rfl⟩ at₀ node rfl named compared root res hl hq

/-- An activation in use that a call began, at a turn at which its frame runs,
is linked to the call in the store of turn `p`. -/
theorem Setting.linked {e : EntryCall T} (H : Setting prog c r env e ms p) {j n : Nat} {s₀ s : StrandId}
    {st₀ st : Strand P} {g fr : Frame P} {gn : String} {k i : Nat} {gf f : Fn T K} {gb b : BodyView T}
    {site : CallSite} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act)
    (at₀ : AtNode prog r g.point gn k gf gb) (reached₀ : k ∈ reachableVertices gb)
    (node : (gb.node k).callSite? = some site) (after : j < n) (path : n ≤ p) (used : InUse c env ms p fr.act)
    (run : RunningFrame c env (ms n) s st fr) (at' : AtNode prog r fr.point site.callee i f b)
    (reached : i ∈ reachableVertices b) :
    heldWellFormed (g.recalled (ms j).store (ms p).store) g.act = true ∧ ∃ ch,
      Linked (ParamKept (ms p) f.boundary) (r.states gn k) (r.val (ms j) g) (g.recalled (ms j).store (ms p).store) g.act
        (g.seenTargets (r.targets (ms j) g)) f.boundary site.args (r.states site.callee i) (r.val (ms n) fr)
        ((fr.recalled (ms n).store (ms p).store).renamed g.rooted) fr.act ch  :=
  linked_at H.paths H.names H.run begins at₀ reached₀ node after path
    (H.kept _ path).1 (H.passed.called _ used) run at' reached

/-- Where a function's covers are apart, a pair of locations that true answers
separated at an earlier turn is separated on grounds that are true in the store
of turn `p`. -/
theorem Setting.truly {e : EntryCall T} (H : Setting prog c r env e ms p) {j : Nat} {s : StrandId} {st : Strand P}
    {g : Frame P} {gn : String} {k : Nat} {gf : Fn T K} {gb : BodyView T} {l l' : Loc T} (le : j ≤ p)
    (run : RunningFrame c env (ms j) s st g) (at₀ : AtNode prog r g.point gn k gf gb)
    (apart : CoversApart (ParamKept (ms p) gf.boundary) gf.boundary (r.states gn k) (r.val (ms j) g)
      (g.recalled (ms j).store (ms p).store) g.act)
    (held : heldWellFormed (g.recalled (ms j).store (ms p).store) g.act = true)
    (sep : SeparatedByTrue (r.states gn k).tc ((r.states gn k).withRow gf.boundary).pr (r.val (ms j) g)
      (g.view (ms j).store) g.act l l') (kept : RootsKept (ParamKept (ms p) gf.boundary) l.known.root l'.known.root) :
    Grounded (r.states gn k) (r.val (ms j) g) (g.view (ms j).store) (g.recalled (ms j).store (ms p).store) g.act
      l l' := by
  refine grounded apart (fun w cv x l _ root res => (H.paths.rooted _ _ _ _ res).trans root) ?_ ?_ (H.cells gn k)
    held sep kept
  · intro x a u v param opened hu hv
    rw [rootSel_recall] at hu hv
    exact (H.kept _ le).2.1 s st g gn k gf x a u v run at₀.site at₀.fn param opened hu hv
  · intro a t a' t' u v one two ne hu hv
    rw [rootSel_recall] at hu hv
    exact (H.kept _ le).2.2 s st g gn k a a' t t' u v run at₀.site one two ne hu hv

/-- The covers of an activation in use at turn `p`, at each turn at which its
frame runs, are apart in the store of turn `p`, under the frame's names. -/
theorem Setting.apart {e : EntryCall T} (H : Setting prog c r env e ms p) {q : Nat} {act : ActId} {fn : String}
    (began : Began prog r c env ms q act fn) : q ≤ p → InUse c env ms p act →
    ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (i : Nat) (f : Fn T K) (b : BodyView T),
      RunningFrame c env (ms q) s st fr → fr.act = act → AtNode prog r fr.point fn i f b → i ∈ reachableVertices b →
      CoversApart (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) (r.val (ms q) fr)
        (fr.recalled (ms q).store (ms p).store) fr.act := by
  induction began with
  | @start n fn f b j at₀ entryReached =>
    intro path used s st fr i f' b' run same at' reached
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have here : InUse c env ms p fr.act := by
      rw [same]
      exact used
    have referents := (H.passed.called _ here n s st fr fn i f b path run rfl at').2.2 same
    rw [Frame.recalled_plain (H.names.first H.run path run same)]
    rw [same] at referents ⊢
    refine covers_transfer (entry_apart (H.made fn f b at₀) (H.cells _ _) (H.passed.entry used fn f b at₀)
      fun w hw => .inl ⟨w, hw, rfl⟩)
      (H.paths.cells _ _ _ _) ?_ (same_referents referents) recall_closed
    intro w cv x ts mem root res
    obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached entryReached mem root res
    exact ⟨us, res', shapes,
      ((H.kept _ path).1 s st fr fn i f b run at').2.2 same j at₀.site w cv x ts us mem res res'⟩
  | @call j n s₀ st₀ g act gn k gf gb site before begins at₀ reached₀ node after ih =>
    intro path used s st fr i f b run same at' reached
    subst same
    have lt : j < p := Nat.lt_of_lt_of_le after path
    have I := ih (Nat.le_of_lt lt) (InUse.before used begins lt) s₀ st₀ g k gf gb begins.running rfl at₀ reached₀
    obtain ⟨held, ch, linked⟩ := H.linked begins at₀ reached₀ node after path used run at' reached
    have passes := (H.laid.node at₀.fn at₀.body reached₀).2
    rw [fn_name at₀.fn] at passes
    obtain ⟨callee, resolved, ok⟩ := accepted_call passes node
    have here : f.boundary = callee := by
      have resolved := resolved
      unfold boundaryOf at resolved
      rw [at'.fn] at resolved
      exact Option.some.inj resolved
    subst here
    have plain : ∀ x paths l, f.boundary.argument site.args x = some (.ref paths) →
        (r.states gn k).resolve (ch x) = some l → PlainSteps l.allSteps := fun x paths l arg res =>
      H.paths.passed gn gf gb k site paths (ch x) l at₀.fn at₀.body reached₀ node (argument_mem arg)
        (linked.chosen x paths arg) res
    suffices seen : CoversApart (ParamKept (ms p) f.boundary) f.boundary (r.states site.callee i) (r.val (ms n) fr)
        ((fr.recalled (ms n).store (ms p).store).renamed g.rooted) fr.act by
      have back := g.naming.covers (fun x => H.names.rooted_next H.run begins lt (entryName x)) seen
      rwa [g.naming.store] at back
    refine linked.coversApart (E := g.view (ms j).store) (fun kx ky ⟨_, argx⟩ ⟨_, argy⟩ starts mem write hl hr sep => ?_)
      (fun w hw => .inl ⟨w, hw, rfl⟩) plain ok (fun _ _ res => H.paths.rooted _ _ _ _ res)
      (passed_roots (constArgs_site H.consts at₀.fn at₀.body node) resolved
        (accepted_row H.laid.accepted at₀.fn at₀.body) node linked.chosen I.constant)
    refine H.truly (Nat.le_of_lt lt) begins.running at₀ I held (H.answers j lt s₀ st₀ g gn k gf gb site
      _ _ _ _ _ begins.running at₀ node resolved mem write hl hr sep) fun a b ea eb => ⟨?_, ?_⟩
    · exact H.kept_passed at₀ node at'.fn argx (linked.chosen _ _ argx)
        (starts.1.symm.trans ((H.paths.rooted _ _ _ _ hl).symm.trans ea)) kx
    · exact H.kept_passed at₀ node at'.fn argy (linked.chosen _ _ argy)
        (starts.2.symm.trans ((H.paths.rooted _ _ _ _ hr).symm.trans eb)) ky
  | @member j n s₀ st₀ g act gn k gf gb before begins at₀ reached₀ node after ih =>
    intro path used s st fr i f b run same at' reached
    subst same
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have lt : j < p := Nat.lt_of_lt_of_le after path
    have I := ih (Nat.le_of_lt lt) (InUse.before used begins lt) s₀ st₀ g k gf gb
      begins.running rfl at₀ reached₀
    obtain ⟨_, entry, refs⟩ := arguments_meet
      ((H.passed.called _ used n s st fr gn i gf gb path run rfl at').2.1 j s₀ st₀ g k begins after at₀ node)
    refine covers_transfer ((g.naming.after fr.naming).covers entry I) (H.paths.cells _ _ _ _) ?_ refs
      (closed_of_frozen frozen_meet)
    intro w cv x ts mem root res
    obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached reached₀ mem root res
    exact ⟨us, res', shapes, ((H.kept _ path).1 s st fr gn i gf gb run at').2.1 _ s₀ st₀ g
      _ k w cv x ts us begins ⟨j, after, rfl, rfl⟩ at₀ node mem res res'⟩

/-- Compare the entry call and each call that led to this frame, with
their arguments recalled in the current store. -/
theorem Setting.coversAt {e : EntryCall T} (H : Setting prog c r env e ms p)
    {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K}
    (running : RunningFrame c env (ms p) s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) :
    CoversApart (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) (r.val (ms p) fr) (fr.view (ms p).store)
      fr.act := by
  obtain ⟨began, f', b, at_, reached⟩ := H.laid.began H.paths.selfTail H.run running site
  obtain rfl := Option.some.inj (hf.symm.trans at_.fn)
  have used : InUse c env ms p fr.act := by
    obtain ⟨_, _, here, _, _, rest, frames⟩ := running
    exact ⟨st, List.mem_of_find?_eq_some here, fr, by rw [frames]; exact List.mem_cons_self, .self⟩
  exact covers_transfer (H.apart began (Nat.le_refl _) used s st fr i f b running rfl at_ reached) rfl
      (fun _ _ _ ts _ _ res => ⟨ts, res, rfl, rfl⟩)
      (fun _ _ _ _ _ _ hu => ⟨by rw [rootSel_recall]; exact hu,
        fun _ _ => (recall_self _).symm, fun _ _ => (recall_self _).symm⟩)
      (closed_of_frozen fun _ => (recall_self _).symm)

end

/-! ## Where each frame reads its own activation -/

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- `linked_at` with the caller's store as the machine holds it. -/
theorem linked_own (paths : PathsResolveByStep prog r) (turns : RunTo c env ms p) {j n : Nat} {s₀ s : StrandId}
    {st₀ st : Strand P} {g fr : Frame P} {gn : String} {k i : Nat} {gf f : Fn T K} {gb b : BodyView T}
    {site : CallSite} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act)
    (at₀ : AtNode prog r g.point gn k gf gb) (reached₀ : k ∈ reachableVertices gb)
    (node : (gb.node k).callSite? = some site) (after : j < n) (path : n ≤ p)
    (kept : PositionsOn c env prog r ms n)
    (passed : ActivationKeepsArguments c env prog r ms p fr.act)
    (run : RunningFrame c env (ms n) s st fr) (at' : AtNode prog r fr.point site.callee i f b)
    (reached : i ∈ reachableVertices b) :
    heldWellFormed ((ms j).store.recall (ms p).store g.act) g.act = true ∧ ∃ ch,
      Linked (ParamKept (ms p) f.boundary) (r.states gn k) (r.val (ms j) g) ((ms j).store.recall (ms p).store g.act) g.act
        (r.targets (ms j) g) f.boundary site.args (r.states site.callee i) (r.val (ms n) fr)
        ((ms n).store.recall (ms p).store fr.act) fr.act ch := by
  obtain ⟨held, ch, linked⟩ :=
    linked_at paths .own turns begins at₀ reached₀ node after path kept passed run at' reached
  have same : ((ms n).store.recall (ms p).store fr.act).renamed (fun x => x) = (ms n).store.recall (ms p).store fr.act :=
    Store.renamed_id _
  refine ⟨held, ch, ?_⟩
  rw [← same]
  exact linked

theorem Setting.linked_own {e : EntryCall T} (H : Setting prog c r env e ms p) {j n : Nat} {s₀ s : StrandId}
    {st₀ st : Strand P} {g fr : Frame P} {gn : String} {k i : Nat} {gf f : Fn T K} {gb b : BodyView T}
    {site : CallSite} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act)
    (at₀ : AtNode prog r g.point gn k gf gb) (reached₀ : k ∈ reachableVertices gb)
    (node : (gb.node k).callSite? = some site) (after : j < n) (path : n ≤ p) (used : InUse c env ms p fr.act)
    (run : RunningFrame c env (ms n) s st fr) (at' : AtNode prog r fr.point site.callee i f b)
    (reached : i ∈ reachableVertices b) :
    heldWellFormed ((ms j).store.recall (ms p).store g.act) g.act = true ∧ ∃ ch,
      Linked (ParamKept (ms p) f.boundary) (r.states gn k) (r.val (ms j) g) ((ms j).store.recall (ms p).store g.act) g.act
        (r.targets (ms j) g) f.boundary site.args (r.states site.callee i) (r.val (ms n) fr)
        ((ms n).store.recall (ms p).store fr.act) fr.act ch :=
  CallProof.linked_own H.paths H.run begins at₀ reached₀ node after path
    (H.kept _ path).1 (H.passed.called _ used) run at' reached

/-- Where the covers are apart under a valuation, so are the places a node's
answers across parameters separate. -/
theorem Setting.rowsUnder {e : EntryCall T} (H : Setting prog c r env e ms p) {v : Valuation} {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} (running : RunningFrame c env (ms p) s st fr)
    (site : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f)
    (now : CoversApart (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) v (ms p).store fr.act) :
    RowApartOn (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) v (ms p).store fr.act :=
  rowApartOn now (fun _ _ _ _ _ root res => (H.paths.rooted _ _ _ _ res).trans root)
    (fun x a u v param opened hu hv =>
      (H.kept _ (Nat.le_refl _)).2.1 s st fr fn i f x a u v running site hf param opened hu hv)
    fun a t a' t' u v one two ne hu hv =>
      (H.kept _ (Nat.le_refl _)).2.2 s st fr fn i a a' t t' u v running site one two ne hu hv

theorem Setting.rows {e : EntryCall T} (H : Setting prog c r env e ms p) : KeptRowApartAt c env prog r (ms p) :=
  fun _ _ _ _ _ _ running site hf => H.rowsUnder running site hf (H.coversAt running site hf)

/-- The original row may specify a longer interval than the one left. -/
theorem Setting.ranges {e : EntryCall T} (H : Setting prog c r env e ms p) (ordered : NoneTaken (ms p)) :
    RowRangesApartHoldsAt c env prog r (ms p) := by
  intro s st fr fn i f running site hf a b as bs X yes ha hb hx
  have now : CoversApart (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) (r.val (ms p) fr) (ms p).store fr.act :=
    H.coversAt running site hf
  have rows {p q : RPlace T} {ps qs : List (StepR T)} (says : rowApart f.boundary (r.states fn i) p q = true)
      (hp : StepsReached p.steps ps) (hq : StepsReached q.steps qs) :=
    separated_rows now (fun _ _ _ _ _ root res => (H.paths.rooted _ _ _ _ res).trans root)
      (fun x a u v param opened hu hv =>
        (H.kept _ (Nat.le_refl _)).2.1 s st fr fn i f x a u v running site hf param opened hu hv)
      (fun a t a' t' u v one two ne hu hv =>
        (H.kept _ (Nat.le_refl _)).2.2 s st fr fn i a a' t t' u v running site one two ne hu hv)
      (fun _ _ _ _ => ⟨.inr ordered, .inr ordered⟩) says hp hq
  have pair : SeparateNow (r.states fn i).tc (r.val (ms p) fr) (ms p).store fr.act ⟨b.root, bs⟩ ⟨a.root, as⟩ :=
    yes.elim (fun yes => (rows yes ha hb).2) (fun yes => (rows yes hb ha).1)
  obtain ⟨one, two⟩ := pair X (.inr hx)
  exact ⟨fun y hy => (one y hy).swap, two⟩

end

theorem rowApartSound : RowApartSound := by
  intro T K C P _ _ _ _ prog c r env e ms p accepted realized structural members supplied consts paths cells run kept
    answers made passed
  exact (show Setting prog c r env e ms p from
    ⟨run, ⟨accepted, realized.1, structural, members, supplied⟩, consts, paths, cells,
      fun i le =>
        let h := kept _ (run.reaches le (Nat.le_refl _))
        ⟨positionsOn run le h.1, h.2⟩,
      judgmentsOn run answers, made, passed, .own⟩).rows

end CallProof
end Kernel
