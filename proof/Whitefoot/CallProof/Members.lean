module

public import Whitefoot.CallProof.Launches
public import Whitefoot.CallProof.TouchNames

/-!
# Two members of a taken run leave each other's storage [PAR-1, EFF-5]

An access of a frame below a member of an overlapped run that touches a storage
(`PathTouches`) is under a cover of the frame's function, and so the call that
began the frame shows one that touches it too, up to the contribution in the launching function
(`Setting.climb`). There it is under a binding that the member or what it began
has, or under a parameter of the function (`MemberTouches`). The view of the
run lists the second (`MembersListedAt`), so a write of one member and a path
of another that steps through the storage would be two accesses that the
judgment of the run separated (`Setting.members_apart`).

Each access is read under the names of its frame's code (`FrameNaming`). A name
a member inherited stands for a binding that was there when the member began,
so an access under it is external to the member, as one under a parameter is
(`NameHome.classify`). Only a binding begun from the member is its own.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Joins RowComparison

variable {T K C P Q : Type}

section
variable [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}

/-- Of two activations a third was begun from, one was begun from the other. -/
theorem begun_linear (run : RunTo c env ms n) {a b d : ActId} (h : BegunFrom c env ms n b d) :
    BegunFrom c env ms n a d → BegunFrom c env ms n a b ∨ BegunFrom c env ms n b a := by
  induction h with
  | self => exact .inl
  | step before begins lt ih =>
    intro h
    rcases begun_pred run h begins lt with rfl | h'
    · exact .inr (.step before begins lt)
    · exact ih h'

/-- Nothing was begun from two members that one step began. -/
theorem members_part (run : RunTo c env ms n) {j : Nat} {s s' : StrandId} {st st' : Strand P} {g : Frame P}
    {y z : StrandId} {key key' : MemberKey} (hy : MemberBegins c env ms n j s st g y key)
    (hz : MemberBegins c env ms n j s' st' g z key') (ne : y ≠ z) {d : ActId}
    (from_ : BegunFrom c env ms n (y, 0) d) (from' : BegunFrom c env ms n (z, 0) d) : False := by
  have one : ∀ {s s' : StrandId} {st st' : Strand P} {y z : StrandId} {key key' : MemberKey},
      MemberBegins c env ms n j s st g y key → MemberBegins c env ms n j s' st' g z key' → y ≠ z →
      ¬ BegunFrom c env ms n (y, 0) (z, 0) := by
    intro s s' st st' y z key key' hy hz ne h
    rcases begun_pred run h hz.begins hz.lt with e | before
    · exact ne (congrArg Prod.fst e).symm
    · exact begun_after run hy.begins hy.lt before (running_allocated hy.begins.running)
  rcases begun_linear run from' from_ with h | h
  · exact one hy hz ne h
  · exact one hz hy ne.symm h

end

section
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {n : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An activation that a frame began at a node that makes no call is one of the
frame's function. -/
theorem Began.launched (run : RunTo c env ms n) {t j : Nat} {act : ActId} {fn gn : String} {s : StrandId}
    {st : Strand P} {g : Frame P} {k : Nat} {gf : Fn T K} {gb : BodyView T} (began : Began prog r c env ms t act fn)
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < n) (at₀ : AtNode prog r g.point gn k gf gb)
    (node : (gb.node k).callSite? = none) (le : t ≤ n) : gn = fn := by
  rcases began.how with first | ⟨_, _, _, _, _, _, _, _, _, begins₁, at₁, _, node₁, lt₁, _⟩ |
      ⟨_, _, _, _, _, _, _, begins₁, at₁, _, _, lt₁⟩
  · exact absurd first (begun_not_first run begins lt)
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins₁ (Nat.lt_of_lt_of_le lt₁ le)
    obtain ⟨_, rfl, _, rfl⟩ := at₀.same at₁
    rw [node] at node₁
    cases node₁
  · obtain ⟨_, _, rfl⟩ := begins_once run begins lt begins₁ (Nat.lt_of_lt_of_le lt₁ le)
    exact (at₀.same at₁).1

/-- A frame that launches a taken run stands at a node that makes no call. -/
theorem MemberLaunch.node (laid : Laid prog c r) (paths : PathsResolveByStep prog r) (run : RunTo c env ms n)
    {j : Nat} {st : Strand P} {g : Frame P} {members : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {y : StrandId} {key : MemberKey} (h : MemberLaunch c env ms n j st g members cells next y key) :
    ∃ gn k gf gb, AtNode prog r g.point gn k gf gb ∧ k ∈ reachableVertices gb ∧ (gb.node k).callSite? = none := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := h.begins.begins.running
  obtain ⟨fn, at_, _⟩ := (laid.frames_known paths.selfTail run j (Nat.le_of_lt h.begins.lt) st
    (List.mem_of_find?_eq_some look)).1 g (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨_, _, _, _, store, evs, ran⟩ := h.site
  obtain ⟨k, gf, gb, at', reached, none_, _⟩ := laid.overlaps at_ ⟨_, _, _, _, ran⟩
    (List.mem_map.mpr ⟨members[key.index]'h.index, List.getElem_mem h.index, rfl⟩)
  exact ⟨fn, k, gf, gb, at', reached, none_⟩

/-- Descent in the same function through launches alone. A contribution
at the bottom still belongs to the enclosing member's statement. -/
inductive LaunchOnly (prog : Prog T K) (r : Realization T P) (c : C) (env : Env)
    (ms : Nat → Machine P) (n : Nat) (a : ActId) : ActId → Prop
  | self : LaunchOnly prog r c env ms n a a
  | step {j s st} {g : Frame P} {next fn i f b} :
      LaunchOnly prog r c env ms n a g.act →
      BeginsAt c env (ms j) s st g (ms (j + 1)) next → j < n →
      AtNode prog r g.point fn i f b → (b.node i).callSite? = none →
      LaunchOnly prog r c env ms n a next

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem LaunchOnly.begun {a d : ActId} (h : LaunchOnly prog r c env ms n a d) :
    BegunFrom c env ms n a d := by
  induction h with
  | self => exact .self
  | step _ begins lt _ _ ih => exact .step ih begins lt

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem LaunchOnly.of_calls (calls : MembersCallAt c env prog r ms n)
    {j s st g y key d} (start : MemberBegins c env ms n j s st g y key)
    (h : LaunchOnly prog r c env ms n (y, 0) d) : d = (y, 0) := by
  induction h with
  | self => rfl
  | step _ begins lt at_ node ih =>
    exact absurd node (calls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ start lt begins ih at_)

/-- A nested member can stand at a node of the launching function,
whose table includes states opened elsewhere. Restrict the condition
to a contributed path rooted at an open state. -/
def DescendantStatesAt (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (ms : Nat → Machine P) (n : Nat) : Prop :=
  ∀ j t s₀ s st₀ st g₀ g y key fn i f b x o, MemberBegins c env ms n j s₀ st₀ g₀ y key →
    t ≤ n → RunningFrame c env (ms t) s st g → BegunFrom c env ms n (y, 0) g.act → g.act ≠ (y, 0) →
    AtNode prog r g.point fn i f b → x ∈ nodeContributes prog b i → x.path.root = .state o →
    (r.states fn i).openedNames.contains o = false

/-! ## Under the names of each frame -/

section
variable [FrameNaming P]

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A name of a frame below a member stands for a binding begun from the
member, or for one that was there when the member began. In the second case
launches alone lead from the member to the frame. A binding made inside the
member is of the first kind, even where a deeper launch inherits it. -/
theorem NameHome.classify {x : String} {owner : ActId} {h : Frame P} (path : NameHome prog r c env ms n x owner h)
    (run : RunTo c env ms n) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {a : ActId}
    (start : BeginsAt c env (ms j) s st g (ms (j + 1)) a) (lt : j < n)
    (under : BegunFrom c env ms n a h.act) :
    BegunFrom c env ms n a owner ∨
      (LaunchOnly prog r c env ms n a h.act ∧ g.home x = owner ∧ FrameStep.Allocated (ms j) owner) := by
  induction path with
  | localAt eq _ => exact .inl (eq.symm ▸ under)
  | member previous edge early node none_ _ ih =>
    rcases begun_pred run under edge early with eq | before
    · subst a
      obtain ⟨rfl, _, rfl⟩ := begins_once run start lt edge early
      have le := Nat.le_of_lt early
      exact .inr ⟨.self, previous.lookup, begun_allocated (run.before le)
        (begun_at run le previous.descends (running_allocated edge.running)) (running_allocated edge.running)⟩
    · rcases ih before with local_ | ⟨chain, home, old⟩
      · exact .inl local_
      · exact .inr ⟨.step chain edge early node none_, home, old⟩

#print axioms NameHome.classify

/-- The occurrence stays at its own node even across nested launches.
Each edge hands on the same arguments, wherever each frame keeps them. -/
theorem LaunchOnly.referents (H : Setting prog c r env e ms n)
    {j s st g y key d gn i gf gb} (start : MemberBegins c env ms n j s st g y key)
    (at₀ : AtNode prog r g.point gn i gf gb) (node : (gb.node i).callSite? = none)
    (h : LaunchOnly prog r c env ms n (y, 0) d) :
    InUse c env ms n d → ∀ t z actor fr fn k f b, t ≤ n → RunningFrame c env (ms t) z actor fr →
      fr.act = d → AtNode prog r fr.point fn k f b →
      gn = fn ∧ SameArguments f.boundary (ms n).store (ms t).store fr (ms j).store g := by
  induction h with
  | self =>
    intro used t z actor fr fn k f b le run act at_
    have begins : BeginsAt c env (ms j) s st g (ms (j + 1)) fr.act := by rw [act]; exact start.begins
    have lt := begun_later H.run begins start.lt .self le (running_allocated run)
    obtain rfl := (H.known le run at_).1.launched H.run begins start.lt at₀ node le
    have eq : gf = f := Option.some.inj (at₀.fn.symm.trans at_.fn)
    subst gf
    have eq : gb = b := Option.some.inj (at₀.body.symm.trans at_.body)
    subst gb
    rw [← act] at used
    exact ⟨rfl, (H.passed.called _ used t z actor fr _ k f b le run rfl at_).2.1 j s st g i begins lt at₀ node⟩
  | @step q s' st' g' next gn' i' gf' gb' _ begins lt at' none_ ih =>
    intro used t z actor fr fn k f b le run act at_
    subst next
    have after := begun_later H.run begins lt .self le (running_allocated run)
    obtain rfl := (H.known le run at_).1.launched H.run begins lt at' none_ le
    have eq : gf' = f := Option.some.inj (at'.fn.symm.trans at_.fn)
    subst gf'
    have eq : gb' = b := Option.some.inj (at'.body.symm.trans at_.body)
    subst gb'
    obtain ⟨name, prev⟩ := ih (InUse.before used begins lt) q s' st' g' _ i' f b (Nat.le_of_lt lt) begins.running rfl at'
    refine ⟨name, ?_⟩
    intro w cv x u mem root hu
    obtain ⟨mid, right⟩ := (H.passed.called _ used t z actor fr _ k f b le run rfl at_).2.1
      q s' st' g' i' begins after at' none_ w cv x u mem root hu
    obtain ⟨first, left⟩ := prev w cv x u mem root mid
    exact ⟨first, fun p hp => ⟨(right.1 p hp).1, (left.1 p hp).2⟩,
      fun a ha => ⟨(right.2 a ha).1, (left.2 a ha).2⟩⟩

/-- An access that a node in the launching function of member `y` contributes
touches the storage at `w` in the store of turn `n`. It is under parameter `z`
of the function, or under a binding `z` that was not begun from the member. -/
structure MemberAccess (k : Bool) (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P)
    (n : Nat) (y : StrandId) (w : Place) (t : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat)
    (f : Fn T K) (b : BodyView T) (x : PathAccess) (z : String) : Prop where
  upto : t ≤ n
  running : RunningFrame c env (ms t) s st fr
  localFrame : LaunchOnly prog r c env ms n (y, 0) fr.act
  used : InUse c env ms n fr.act
  node : AtNode prog r fr.point fn i f b
  bound : i < b.nodes.length
  mem : x ∈ nodeContributes prog b i
  write : k = true → x.write = true
  root : x.path.root = .refParam z ∨ x.path.root = .binding z ∧ ¬ BegunFrom c env ms n (y, 0) (fr.home z)
  touches : PathTouches k (r.states fn i) (r.val (ms t) fr) (fr.recalled (ms t).store (ms n).store) fr.act
    (fr.seenTargets (r.targets (ms t) fr)) x.path (w.renamed fr.rooted)

/-- Member `y`, or what it began, touches the storage at `w`: the storage is of
one of its bindings, or an access in its launching function touches it. -/
def MemberTouches (k : Bool) (prog : Prog T K) (r : Realization T P) (c : C) (env : Env) (ms : Nat → Machine P)
    (n : Nat) (y : StrandId) (w : Place) : Prop :=
  (∃ d i, w.root = .binding d i ∧ BegunFrom c env ms n (y, 0) d) ∨
    ∃ t s st fr fn i f b x z, MemberAccess k prog r c env ms n y w t s st fr fn i f b x z

section
variable {k : Bool} {j : Nat} {s₀ : StrandId} {st₀ : Strand P} {g₀ : Frame P} {y : StrandId} {key : MemberKey}
  {w : Place}

/-- An access of a frame that member `y` began touches a storage: the member
does, where each cover of the frame's function that touches it says so. -/
theorem Setting.enter (H : Setting prog c r env e ms n) (shut : DescendantStatesAt c env prog r ms n)
    (passes : MembersPassNoStateAt c env prog r ms n)
    (nf : w.root.isFrozen = false) (const : ∀ o, w.root ≠ .constant o) (begins : MemberBegins c env ms n j s₀ st₀ g₀ y key) {t : Nat} {s : StrandId}
    {st : Strand P} {g : Frame P} {gn : String} {i : Nat} {gf : Fn T K} {gb : BodyView T} {a : PathAccess}
    (from_ : BegunFrom c env ms n (y, 0) g.act) (le : t ≤ n) (run : RunningFrame c env (ms t) s st g)
    (at₀ : AtNode prog r g.point gn i gf gb) (bound : i < gb.nodes.length) (mem : a ∈ nodeContributes prog gb i)
    (write : k = true → a.write = true)
    (opened : ∀ o, a.path.root = .state o → (r.states gn i).openedNames.contains o = true)
    (used : InUse c env ms n g.act)
    (above : (¬ LaunchOnly prog r c env ms n (y, 0) g.act) → CoverTouches k gf.boundary (r.states gn i) (r.val (ms t) g)
      (g.recalled (ms t).store (ms n).store) g.act (w.renamed g.rooted) → MemberTouches k prog r c env ms n y w)
    (touches : PathTouches k (r.states gn i) (r.val (ms t) g) (g.recalled (ms t).store (ms n).store) g.act
      (g.seenTargets (r.targets (ms t) g)) a.path (w.renamed g.rooted)) : MemberTouches k prog r c env ms n y w := by
  have reached := (H.known le run at₀).2
  obtain ⟨v, hv, roots⟩ := touch_root ((g.rooted_isFrozen w.root).trans nf) (H.paths.rooted gn i a.path) touches
  cases root : a.path.root with
  | binding x =>
    rw [root] at hv
    obtain rfl : Sel.one (Place.binding g.act x) = v := Option.some.inj hv
    have own := roots (fun R => R = .binding g.act x)
      ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩
    have named : w.root = .binding (g.home x) x := (Frame.rooted_back own).trans (g.rooted_act x)
    rcases ((H.names.homes t le st (running_mem run).1 g (running_mem run).2 x).mono le).classify H.run begins.begins
      begins.lt from_ with inner | ⟨chain, _, old⟩
    · exact .inl ⟨g.home x, x, named, inner⟩
    · exact .inr ⟨t, s, st, g, gn, i, gf, gb, a, x, le, run, chain, used, at₀, bound, mem, write,
        .inr ⟨root, fun inner => begun_after H.run begins.begins begins.lt inner old⟩, touches⟩
  | constant o =>
    rw [root] at hv
    obtain rfl : Sel.one ⟨.constant o, []⟩ = v := Option.some.inj hv
    have own := roots (fun R => R = .constant o)
      ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩
    exact absurd ((Frame.rooted_back own).trans (g.rooted_constant o)) (const o)
  | state o =>
    by_cases own : g.act = (y, 0)
    · exact absurd root (passes j t s₀ s st₀ st g₀ g y key gn i gf gb a o begins le run own at₀ mem)
    · have no := shut j t s₀ s st₀ st g₀ g y key gn i gf gb a o begins le run from_ own at₀ mem root
      rw [opened o root] at no
      cases no
  | refParam z =>
    by_cases own : LaunchOnly prog r c env ms n (y, 0) g.act
    · exact .inr ⟨t, s, st, g, gn, i, gf, gb, a, z, le, run, own, used, at₀, bound, mem, write, .inl root, touches⟩
    · refine above own (cover_of_touch ((g.rooted_isFrozen w.root).trans nf) (accepted_row H.laid.accepted at₀.fn at₀.body)
        bound mem write root
        (H.paths.cut gn i) (fun v cv l hc rt res => ?_)
        (H.paths.projection gn gf gb i at₀.fn at₀.body (ms t) g at₀.site a mem z root) touches)
      obtain ⟨ts, eq, _⟩ := H.paths.own gn gf gb i v cv z l at₀.fn at₀.body reached hc rt res
      exact ⟨ts, eq⟩

/-- A cover that touches a storage, of a frame that member `y` began, says that
the member does. -/
theorem Setting.climb (H : Setting prog c r env e ms n) (shut : DescendantStatesAt c env prog r ms n)
    (passes : MembersPassNoStateAt c env prog r ms n)
    (nf : w.root.isFrozen = false) (const : ∀ o, w.root ≠ .constant o)
    (begins : MemberBegins c env ms n j s₀ st₀ g₀ y key) {a : ActId} (h : BegunFrom c env ms n (y, 0) a) :
    InUse c env ms n a → (¬ LaunchOnly prog r c env ms n (y, 0) a) →
    ∀ (t : Nat) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (fd : Fn T K) (bd : BodyView T),
      t ≤ n → RunningFrame c env (ms t) s st fr → fr.act = a → AtNode prog r fr.point fn i fd bd →
      CoverTouches k fd.boundary (r.states fn i) (r.val (ms t) fr) (fr.recalled (ms t).store (ms n).store) fr.act
        (w.renamed fr.rooted) →
      MemberTouches k prog r c env ms n y w := by
  induction h with
  | self => exact fun _ no => absurd .self no
  | @step j' s' st' g next before begins' lt ih =>
    intro used outside t s st fr fn i fd bd le run same at' touches
    subst same
    have usedg := InUse.before used begins' lt
    obtain ⟨began, reached⟩ := H.known le run at'
    rcases began.how with first | ⟨_, _, st₁, _, gn, k', gf, gb, site, begins₁, at₀, reached₀, node, lt', rfl⟩ |
        ⟨_, _, st₁, _, k', gf, gb, begins₁, at₀, reached₀, node, lt'⟩
    · exact absurd first (begun_not_first H.run begins' lt)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
      obtain ⟨_, ch, linked⟩ := H.linked begins₁ at₀ reached₀ node lt' le used run at' reached
      rw [Frame.rooted_plain (H.names.called H.run le run begins₁ lt' at₀ node), Place.renamed_id] at touches
      have seen := g.naming.touched (fun y => H.names.rooted_next H.run begins₁ lt (entryName y)) touches
      obtain ⟨a, ha, write, ⟨z, paths, arg, start⟩, there⟩ := linked.touch
        (fun w hw => .inl ⟨w, hw, rfl⟩)
        (fun en hen paths arg l l' res res' => H.paths.called gn gf gb k' site fd bd i paths (ch en.root) en l l' at₀.fn
          at₀.body reached₀ node at'.fn at'.body reached hen arg (linked.chosen en.root paths arg) res res')
        (fun x paths l arg res => H.paths.passed gn gf gb k' site paths (ch x) l at₀.fn at₀.body reached₀ node
          (argument_mem arg) (linked.chosen x paths arg) res) seen
      refine H.enter shut passes nf const begins before (Nat.le_of_lt lt) begins₁.running at₀ (call_bound node)
        (call_contributes node (boundary_of at'.fn) ha) write (fun o root => ?_)
        usedg (fun no cover => ih usedg no j' s' st₁ g gn k' gf gb (Nat.le_of_lt lt) begins₁.running rfl at₀ cover) there
      exact H.paths.opened gn gf gb k' site paths (ch z) o at₀.fn at₀.body reached₀ node (argument_mem arg)
        (linked.chosen z paths arg) (start.symm.trans root)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once H.run begins' lt begins₁ (Nat.lt_of_lt_of_le lt' le)
      obtain rfl : gf = fd := Option.some.inj (at₀.fn.symm.trans at'.fn)
      obtain rfl : gb = bd := Option.some.inj (at₀.body.symm.trans at'.body)
      have no : ¬ LaunchOnly prog r c env ms n (y, 0) g.act :=
        fun prev => outside (.step prev begins₁ lt at₀ node)
      obtain ⟨_, entry, same⟩ := arguments_meet
        ((H.passed.called _ used t s st fr fn i gf gb le run rfl at').2.1 j' s' st₁ g k' begins₁ lt' at₀ node)
      refine ih usedg no j' s' st₁ g fn k' gf gb (Nat.le_of_lt lt) begins₁.running rfl at₀
        (touches_back entry (touch_transfer frozen_meet touches (H.paths.cells _ _ _ _) ?_ same))
      intro v cv z ts mem root res
      obtain ⟨us, res', shapes⟩ := covers_alike H.paths at₀.fn at₀.body reached reached₀ mem root res
      exact ⟨us, res', shapes, ((H.kept _ le).1 s st fr fn i gf gb run at').2.1 _ s'
        st₁ g _ k' v cv z ts us begins₁ ⟨j', lt', rfl, rfl⟩ at₀ node mem res res'⟩

/-- A write shown at a node of a frame that member `y` began names a storage:
the member touches it. -/
theorem Setting.wrote (H : Setting prog c r env e ms n) (shut : DescendantStatesAt c env prog r ms n)
    (passes : MembersPassNoStateAt c env prog r ms n)
    (nf : w.root.isFrozen = false) (const : ∀ o, w.root ≠ .constant o)
    (begins : MemberBegins c env ms n j s₀ st₀ g₀ y key) {t : Nat} {s : StrandId} {st : Strand P} {g : Frame P}
    (from_ : BegunFrom c env ms n (y, 0) g.act) (used : InUse c env ms n g.act) (le : t ≤ n)
    (run : RunningFrame c env (ms t) s st g) (names : r.WriteNames prog (ms t) g (ms n).store w) :
    MemberTouches true prog r c env ms n y w := by
  obtain ⟨gn, i, gf, gb, at₀, bound, a, mem, write, opened, reaches⟩ := names
  exact H.enter shut passes nf const begins from_ le run at₀ bound mem (fun _ => write) opened
    used (fun no cover => H.climb shut passes nf const begins from_ used no t s st g gn i gf gb le run rfl at₀ cover)
    (reaches_touches.mp reaches)

end

end

/-! ## Where each frame reads its own activation -/

/-- The view of a run lists an access of a member's first frame, at a location
that touches the storage in the launch's frame as the access does in the
member's. -/
theorem Setting.at_launch {R : RunReading P Q T} (H : Setting prog c r env e ms n)
    (calls : MembersCallAt c env prog r ms n) (listed : MembersListedAt c env prog r R ms n) {j : Nat} {st : Strand P} {g : Frame P} {y : StrandId}
    {key : MemberKey} (begins : MemberBegins c env ms n j st.id st g y key) {gn : String} {k₀ : Nat} {gf : Fn T K}
    {gb : BodyView T} (at₀ : AtNode prog r g.point gn k₀ gf gb) (node : (gb.node k₀).callSite? = none)
    (used : InUse c env ms n (y, 0)) {k : Bool} {w : Place} {t : Nat} {s' : StrandId} {st' : Strand P} {fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {x : PathAccess} {z : String}
    (nf : w.root.isFrozen = false) (A : MemberAccess k prog r c env ms n y w t s' st' fr fn i f b x z) :
    gf.boundary.RowNames z ∧
      (∃ v, rootSel (ms j).store g.act (.refParam z) = some v ∧ ∀ ok : Root → Prop, v.RootsIn ok → ok w.root) ∧
      ∃ u ∈ ((R.views g.point).member key.index).accesses, ∃ q l, u.own = false ∧ u.use.cell? = none ∧
        (k = true → u.use.writes = true) ∧ u.place = some q ∧ R.loc g.point q = some l ∧
        l.known.root = .refParam z ∧ LocTouches k (r.states gn k₀).tc (r.val (ms j) g)
          ((ms j).store.recall (ms n).store g.act) g.act (r.targets (ms j) g) l w := by
  obtain ⟨le, run, chain, _, at', bound, mem, write, (root | ⟨_, away⟩), touches⟩ := A
  rotate_left
  · exact absurd chain.begun away
  have touches : PathTouches k (r.states fn i) (r.val (ms t) fr) ((ms t).store.recall (ms n).store fr.act) fr.act
      (r.targets (ms t) fr) x.path w := touches
  have act := chain.of_calls calls begins
  have after := begun_later H.run begins.begins begins.lt chain.begun le (running_allocated run)
  obtain ⟨rfl, same⟩ := chain.referents H begins at₀ node (by rw [act]; exact used) t s' st' fr fn i f b le run rfl at'
  have same : SameReferents f.boundary (ms n).store (ms t).store fr.act (ms j).store g.act := same
  obtain rfl : gf = f := Option.some.inj (at₀.fn.symm.trans at'.fn)
  obtain rfl : gb = b := Option.some.inj (at₀.body.symm.trans at'.body)
  obtain ⟨en, he, name, _⟩ := stated_by_row (accepted_row H.laid.accepted at₀.fn at₀.body) bound mem root
  have refs := fun v => same_referents same _ _ z v (row_cover he) (congrArg SRoot.refParam name)
  obtain ⟨v, hv, roots⟩ := touch_root nf (H.paths.rooted gn i x.path) touches
  rw [root] at hv
  have hv₀ := (refs v hv).1
  rw [rootSel_recall] at hv₀
  obtain ⟨l, res, loc⟩ := touches
  obtain ⟨u, hu, q, l', own, cell, uses, place, named, reads⟩ := listed j t st.id s' st st' g fr y key gn i gf gb x z l begins
    after le run act at' mem root res
  have from_ : l.known.root = .refParam z := (H.paths.rooted _ _ _ _ res).trans root
  have to_ : l'.known.root = .refParam z := (reads_root reads).symm.trans from_
  have loc' := loc.alike reads (u := (ms j).store.recall (ms n).store g.act) (b := g.act) (by
    rw [from_, to_]
    exact refs) (fun _ => (recall_other rfl).trans (recall_other rfl).symm)
  rw [H.paths.cells gn i gn k₀] at loc'
  exact ⟨⟨en, he, name⟩, ⟨v, hv₀, roots⟩, u, hu, q, l', own, cell, fun e => uses (write e), place, named, to_, loc'⟩

/-- Where a permitted run launched two members, no write of the one names a
storage that a path of the other steps through. -/
theorem Setting.members_apart {J : Judges Q} {R : RunReading P Q T} (H : Setting prog c r env e ms n)
    (rows : RowsStayLocalIn c env (ms n)) (reads : RunsRead c env prog r J R ms n) {j : Nat} {st : Strand P}
    {g : Frame P} {members members' : List (P × List (String × Held))} {cells cells' : List Cell} {next next' : P}
    {y z : StrandId} {key key' : MemberKey} (hy : MemberLaunch c env ms n j st g members cells next y key)
    (hz : MemberLaunch c env ms n j st g members' cells' next' z key') (ne : y ≠ z)
    (permits : (R.views g.point).permits J = true)
    (held : heldWellFormed ((ms j).store.recall (ms n).store g.act) g.act = true) (usedy : InUse c env ms n (y, 0))
    (usedz : InUse c env ms n (z, 0)) {w : Place} (nf : w.root.isFrozen = false) (writes : MemberTouches true prog r c env ms n y w)
    (steps : MemberTouches false prog r c env ms n z w) : False := by
  obtain ⟨gn, k₀, gf, gb, at₀, reached₀, node⟩ := hy.node H.laid H.paths H.run
  have lt := hy.begins.lt
  have running := hy.begins.begins.running
  -- A storage of a binding of what a member began is under no parameter of the starter.
  have parted : ∀ {x : StrandId} {k : MemberKey}, MemberBegins c env ms n j st.id st g x k → ∀ {p : String} {d : ActId}
      {i : String}, w.root = .binding d i → BegunFrom c env ms n (x, 0) d →
      (∃ v, rootSel (ms j).store g.act (.refParam p) = some v ∧ ∀ ok : Root → Prop, v.RootsIn ok → ok w.root) →
      False := by
    rintro x k hx p d i root from_ ⟨v, hv, roots⟩
    obtain ⟨reach, _, look, _, _, _, frames⟩ := running
    exact begun_after H.run hx.begins hx.lt from_ (roots _ (start_old reach
      (MemberRestriction.localRows (H.run.reaches (Nat.le_of_lt lt) (Nat.le_refl _)) rows)
      (List.mem_of_find?_eq_some look) (head_framed frames) hv) d i root)
  rcases writes with ⟨d, i, root, from_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, A⟩ <;>
    rcases steps with ⟨d', i', root', from'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, A'⟩
  · obtain ⟨rfl, _⟩ := Root.binding.inj (root.symm.trans root')
    exact members_part H.run hy.begins hz.begins ne from_ from'
  · exact parted hy.begins root from_ (H.at_launch reads.calls reads.listed hz.begins at₀ node usedz nf A').2.1
  · exact parted hz.begins root' from' (H.at_launch reads.calls reads.listed hy.begins at₀ node usedy nf A).2.1
  · obtain ⟨names, _, u, hu, q, l, own, none_, uses, place, loc, root, there⟩ :=
      H.at_launch reads.calls reads.listed hy.begins at₀ node usedy nf A
    obtain ⟨names', _, u', hu', q', l', own', _, _, place', loc', root', there'⟩ :=
      H.at_launch reads.calls reads.listed hz.begins at₀ node usedz nf A'
    obtain ⟨⟨xs, view, len⟩, states⟩ :=
      reads.viewed j lt st.id st g members cells next gn k₀ gf gb running hy.site hy.choice at₀
    obtain ⟨⟨xs', view', len'⟩, _⟩ :=
      reads.viewed j lt st.id st g members' cells' next' gn k₀ gf gb running hz.site hz.choice at₀
    obtain rfl : xs = xs' := SiteView.run.inj (view.symm.trans view')
    have index : key.index ≠ key'.index := fun e => ne (by rw [hy.id, hz.id, e])
    have separate : J.separate q q' = .proved := by
      rw [view] at permits hu hu'
      exact run_separate permits none_ (by rw [len]; exact hy.index) (by rw [len']; exact hz.index) index hu hu' own
        own' (uses rfl) place place'
    have sep : R.Separated J g.point l l' :=
      ⟨key.index, key'.index, q, q', index, ⟨u, hu, place⟩, ⟨u', hu', place'⟩, separate, loc, loc'⟩
    have judged := reads.separates j st.id st g members cells next lt running hy.site hy.choice l l' sep
    rw [states] at judged
    have truly := reads.judged j lt st.id st g members cells next gn k₀ gf gb l l' running hy.site hy.choice at₀ sep
      judged
    have usedg : InUse c env ms n g.act := InUse.before usedy hy.begins.begins lt
    have apart := H.apart (H.known (Nat.le_of_lt lt) running at₀).1 (Nat.le_of_lt lt) usedg st.id st g k₀ gf gb running
      rfl at₀ reached₀
    refine touches_apart nf there there' (H.truly (Nat.le_of_lt lt) running at₀ apart held truly fun a b ea eb => ?_)
    obtain rfl := SRoot.refParam.inj (root.symm.trans ea)
    obtain rfl := SRoot.refParam.inj (root'.symm.trans eb)
    exact ⟨.inl names, .inl names'⟩

end

end CallProof
end Kernel
