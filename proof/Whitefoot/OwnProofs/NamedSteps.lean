module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.SitePlaces
public import Whitefoot.MemberSteps
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.RowNext

/-!
# A step of a machine whose roots have other names

`Reading g f m n` says that machine `n` holds what `m` holds with its roots
renamed by `g` and its strands read by `f`. The two may have points of different
types, and nothing relates their traces: an event keeps the name its statement
had, while `Machine.asSource` renames the whole trace by the members that run
now.

Each operation a step is made of then leads from `n` to a reading of what it
leads to from `m`, with the same effects. An activation that begins or ends in
the step has the same name in both (`Fixed`). Nothing is asked of the rows here.
-/

@[expose] public section


namespace Kernel

/-- What a strand still owes, in other names. An activation it retires is a
called function's, which no exchange of a member's names moves. -/
def Pending.renamed (g : Root → Root) : Pending → Pending
  | .release p walk => .release (p.renamed g) walk
  | .endOfLife o r => .endOfLife o (r.map (Place.renamed g))
  | .drop act => .drop act

namespace NamedSteps

variable {P Q : Type} {g : Root → Root}

/-- The renamings a machine is read under. -/
structure Names (g : Root → Root) : Prop where
  map : RootMap g
  inj : ∀ a b, g a = g b → a = b

/-- The renaming moves no binding of the activation. -/
def Fixed (g : Root → Root) (act : ActId) : Prop := ∀ n, g (.binding act n) = .binding act n

theorem Names.object (R : Names g) (k : ObjKind) (o : ObjId) : g (k.root o) = k.root o := by
  cases k with
  | shared => exact R.map.state o
  | frozen => exact R.map.frozen o
  | word => exact R.map.word o

theorem Fixed.owner {act : ActId} (fix : Fixed g act) (R : Names g) (a : ActId) (n : String) :
    ∃ b, g (.binding a n) = .binding b n ∧ (b == act) = (a == act) := by
  obtain ⟨b, e⟩ := R.map.binding a n
  refine ⟨b, e, ?_⟩
  by_cases same : a = act
  · have eq : b = act := by
      rw [same, fix n] at e
      exact (Root.binding.inj e).1.symm
    rw [same, eq]
  · have other : b ≠ act := by
      intro eq
      rw [eq, ← fix n] at e
      exact same (Root.binding.inj (R.inj _ _ e)).1
    rw [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr other]

/-! ## Stores -/

/-- A binding exists under the one name as under the other. -/
def Live (g : Root → Root) (s : Store) : Prop := ∀ r, s.rootExists (g r) = s.rootExists r

theorem Live.same {s t : Store} (h : Live g s) (acts : t.acts = s.acts) : Live g t := by
  have same : ∀ r, t.rootExists r = s.rootExists r := fun r => by
    cases r with
    | binding a n => exact congrArg (fun l : List ActId => l.contains a) acts
    | _ => rfl
  exact fun r => (same (g r)).trans ((h r).trans (same r).symm)

theorem Live.of (R : Names g) {s : Store}
    (acts : ∀ a b n, g (.binding a n) = .binding b n → s.acts.contains b = s.acts.contains a) : Live g s := by
  intro r
  cases r with
  | binding a n =>
    obtain ⟨b, e⟩ := R.map.binding a n
    exact (congrArg s.rootExists e).trans (acts a b n e)
  | state o => exact congrArg s.rootExists (R.map.state o)
  | constant x => exact congrArg s.rootExists (R.map.constant x)
  | frozen o => exact congrArg s.rootExists (R.map.frozen o)
  | word o => exact congrArg s.rootExists (R.map.word o)

theorem Live.acts {s : Store} (h : Live g s) {a b : ActId} {n : String} (e : g (.binding a n) = .binding b n) :
    s.acts.contains b = s.acts.contains a :=
  (congrArg s.rootExists e).symm.trans (h (.binding a n))

/-- What a root of the activation holds. -/
def heldBy (act : ActId) (h : Held) : Root → Option Held
  | .binding a _ => if a == act then some h else none
  | _ => none

theorem activation_heldBy (s : Store) (act : ActId) :
    s.activation act = s.roots.filterMap fun x => heldBy act x.2 x.1 :=
  congrArg (fun k => List.filterMap k s.roots) (funext fun x => by
    obtain ⟨r, h⟩ := x
    cases r <;> rfl)

theorem heldBy_renamed (R : Names g) {act : ActId} (fix : Fixed g act) (h : Held) (r : Root) :
    heldBy act (h.renamed g) (g r) = (heldBy act h r).map (Held.renamed g) := by
  cases r with
  | binding a n =>
    obtain ⟨b, e, same⟩ := fix.owner R a n
    rw [e]
    show (if b == act then some (h.renamed g) else none) =
      (if a == act then some h else none).map (Held.renamed g)
    rw [same]
    cases a == act <;> rfl
  | state o => exact congrArg (heldBy act (h.renamed g)) (R.map.state o)
  | constant x => exact congrArg (heldBy act (h.renamed g)) (R.map.constant x)
  | frozen o => exact congrArg (heldBy act (h.renamed g)) (R.map.frozen o)
  | word o => exact congrArg (heldBy act (h.renamed g)) (R.map.word o)

theorem activation_renamed (R : Names g) {act : ActId} (fix : Fixed g act) (s : Store) :
    (s.renamed g).activation act = (s.activation act).map (Held.renamed g) := by
  rw [activation_heldBy, activation_heldBy, List.map_filterMap]
  refine (List.filterMap_map (f := fun x : Root × Held => (g x.1, x.2.renamed g))).trans ?_
  exact congrArg (fun k => List.filterMap k s.roots) (funext fun x => heldBy_renamed R fix x.2 x.1)

theorem releaseWork_renamed (h : Held) : (h.renamed g).releaseWork = h.releaseWork := by
  cases h <;> rfl

theorem activation_work (R : Names g) {act : ActId} (fix : Fixed g act) (s : Store) :
    ((s.renamed g).activation act).any Held.releaseWork = (s.activation act).any Held.releaseWork := by
  rw [activation_renamed R fix, List.any_map]
  exact congrArg (List.any (s.activation act)) (funext releaseWork_renamed)

/-- With no copies an activation's values are all it holds. -/
theorem held_plain (s : Store) (act : ActId) : s.held act [] = s.activation act := by
  refine Eq.trans ?_ (activation_heldBy s act).symm
  exact congrArg (fun k => List.filterMap k s.roots) (funext fun x => by
    obtain ⟨r, h⟩ := x
    cases r with
    | binding a n =>
      show (if a == act && !false then some h else none) = if a == act then some h else none
      rw [Bool.not_false, Bool.and_true]
    | _ => rfl)

/-- A root no end of the activation removes. -/
def staysAfter (act : ActId) : Root → Bool
  | .binding a _ => a != act
  | _ => true

theorem staysAfter_renamed (R : Names g) {act : ActId} (fix : Fixed g act) (r : Root) :
    staysAfter act (g r) = staysAfter act r := by
  cases r with
  | binding a n =>
    obtain ⟨b, e, same⟩ := fix.owner R a n
    rw [e]
    exact congrArg (!·) same
  | state o => exact congrArg (staysAfter act) (R.map.state o)
  | constant x => exact congrArg (staysAfter act) (R.map.constant x)
  | frozen o => exact congrArg (staysAfter act) (R.map.frozen o)
  | word o => exact congrArg (staysAfter act) (R.map.word o)

theorem drop_roots (s : Store) (act : ActId) :
    s.dropActivation act =
      { roots := s.roots.filter fun x => staysAfter act x.1, acts := s.acts.filter (· != act) } :=
  congrArg (fun k => ({ roots := s.roots.filter k, acts := s.acts.filter (· != act) } : Store)) (funext fun x => by
    obtain ⟨r, h⟩ := x
    cases r <;> rfl)

theorem drop_renamed (R : Names g) {act : ActId} (fix : Fixed g act) (s : Store) :
    (s.renamed g).dropActivation act = (s.dropActivation act).renamed g := by
  rw [drop_roots, drop_roots]
  have same : ((s.roots.map fun x => (g x.1, x.2.renamed g)).filter fun x => staysAfter act x.1) =
      (s.roots.filter fun x => staysAfter act x.1).map fun x => (g x.1, x.2.renamed g) := by
    rw [List.filter_map]
    exact congrArg (fun k => (s.roots.filter k).map fun x => (g x.1, x.2.renamed g))
      (funext fun x => staysAfter_renamed R fix x.1)
  exact congrArg (fun l => ({ roots := l, acts := s.acts.filter (· != act) } : Store)) same

private theorem contains_others (l : List ActId) (a act : ActId) :
    (l.filter (· != act)).contains a = (l.contains a && a != act) := by
  rw [Bool.eq_iff_iff]
  simp

theorem Live.drop {s : Store} (h : Live g s) (R : Names g) {act : ActId} (fix : Fixed g act) :
    Live g (s.dropActivation act) := by
  refine .of R fun a b n e => ?_
  obtain ⟨c, e', same⟩ := fix.owner R a n
  have eq : c = b := (Root.binding.inj (e'.symm.trans e)).1
  subst eq
  show (s.acts.filter (· != act)).contains c = (s.acts.filter (· != act)).contains a
  rw [contains_others, contains_others, h.acts e]
  exact congrArg (fun x => s.acts.contains a && !x) same

private theorem fold_renamed (R : Names g) {act : ActId} (fix : Fixed g act) :
    ∀ (args : List (String × Held)) (s : Store),
      (args.map fun x => (x.1, x.2.renamed g)).foldl (fun t x => t.setRoot (.binding act x.1) (some x.2))
          (s.renamed g) =
        (args.foldl (fun t x => t.setRoot (.binding act x.1) (some x.2)) s).renamed g
  | [], _ => rfl
  | (x, v) :: args, s => by
    have one : (s.renamed g).setRoot (.binding act x) (some (v.renamed g)) =
        (s.setRoot (.binding act x) (some v)).renamed g := by
      have e := s.setRoot_renamed R.inj (.binding act x) (some v)
      rw [fix x] at e
      exact e
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, one]
    exact fold_renamed R fix args _

theorem bind_renamed (R : Names g) {act : ActId} (fix : Fixed g act) (args : List (String × Held)) (s : Store) :
    bindArgs (s.renamed g) act (args.map fun x => (x.1, x.2.renamed g)) = (bindArgs s act args).renamed g :=
  fold_renamed R fix args (s.beginActivation act)

theorem Live.bind {s : Store} (h : Live g s) (R : Names g) {act : ActId} (fix : Fixed g act)
    (args : List (String × Held)) : Live g (bindArgs s act args) := by
  refine .of R fun a b n e => ?_
  obtain ⟨c, e', same⟩ := fix.owner R a n
  have eq : c = b := (Root.binding.inj (e'.symm.trans e)).1
  subst eq
  rw [DescribeProof.SitePlaces.bindArgs_acts, List.contains_cons, List.contains_cons, h.acts e, same]

/-! ## Machines -/

/-- Machine `n` is `m` under the names `g`, each strand as `f` reads it. -/
structure Reading (g : Root → Root) (f : Strand P → Strand Q) (m : Machine P) (n : Machine Q) : Prop where
  store : n.store = m.store.renamed g
  live : Live g m.store
  objects : n.objects = m.objects
  strands : n.strands = m.strands.map f
  walks : n.walks = m.walks
  origins : n.origins = m.origins
  members : n.members = m.members
  ended : n.ended = m.ended
  endedByHost : n.endedByHost = m.endedByHost
  shared : n.shared = m.shared
  hostDone : n.hostDone = m.hostDone
  ends : n.ends = m.ends

/-- How a strand is read: `k` reads its frames, what it owes is renamed, and it
reaches the same objects and copies. -/
structure StrandMap (g : Root → Root) (k : List (Frame P) → List (Frame Q)) (f : Strand P → Strand Q) : Prop where
  id : ∀ st, (f st).id = st.id
  reach : ∀ st, (f st).reach = st.reach
  redirect : ∀ st, (f st).redirect = st.redirect
  pending : ∀ st ps, f { st with pending := ps } = { f st with pending := ps.map (Pending.renamed g) }
  frames : ∀ st fs, f { st with frames := fs } = { f st with frames := k fs }
  completed : ∀ st c, f { st with completed := c } = { f st with completed := c }
  empty : ∀ fs, (k fs).isEmpty = fs.isEmpty

variable {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q} {m m' : Machine P} {n : Machine Q}
  {y y' : StrandId}

namespace Reading

variable (h : Reading g f m n)
include h

/-! ### What a step reads -/

theorem obj (o : ObjId) : n.obj? o = m.obj? o := by
  unfold Machine.obj?
  rw [h.objects]

theorem walk (o : ObjId) : n.walk? o = m.walk? o := by
  unfold Machine.walk?
  rw [h.walks]

theorem counts (o : StrandId) : n.counts o = m.counts o := by
  unfold Machine.counts
  rw [h.origins]

theorem names (R : Names g) : NamedAs g (fun _ => True) m.store n.store := by
  rw [h.store]
  exact Store.named R.inj h.live fun _ _ _ => trivial

theorem get (R : Names g) {p : Place} {v : Held} (held : m.store.get? p = some v) :
    n.store.get? (p.renamed g) = some (v.renamed g) :=
  ((h.names R).get p).trans (congrArg (Option.map (Held.renamed g)) held)

theorem put (R : Names g) {p : Place} {w : Option Held} {t : Store} (put : m.store.put p w = some t) :
    n.store.put (p.renamed g) (w.map (Held.renamed g)) = some (t.renamed g) := by
  rw [h.store, Store.put_renamed R.inj]
  exact congrArg (Option.map (Store.renamed g)) put

theorem defined (R : Names g) (a : Access) (hs : List ObjId) :
    (a.renamed g).defined n.store hs = a.defined m.store hs :=
  (h.names R).defined R.map a hs

/-! ### What a step does -/

theorem edit {t : Store} (acts : t.acts = m.store.acts) :
    Reading g f { m with store := t } { n with store := t.renamed g } :=
  ⟨rfl, h.live.same acts, h.objects, h.strands, h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared,
    h.hostDone, h.ends⟩

theorem emit (y y' : StrandId) (es es' : List EvKind) : Reading g f (m.emit y es) (n.emit y' es') := by
  unfold Machine.emit
  split <;> split <;>
    exact ⟨h.store, h.live, h.objects, h.strands, h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared,
      h.hostDone, h.ends⟩

theorem setObj (o : ObjId) (v : Obj) : Reading g f (m.setObj o v) (n.setObj o v) :=
  ⟨h.store, h.live, by simp only [Machine.setObj, h.objects], h.strands, h.walks,
    h.origins, h.members, h.ended, h.endedByHost, h.shared, h.hostDone, h.ends⟩

theorem setCounts (o : StrandId) (c : Counts) : Reading g f (m.setCounts o c) (n.setCounts o c) :=
  ⟨h.store, h.live, h.objects, h.strands, h.walks,
    congrArg (fun l : List (StrandId × Counts) => (o, c) :: l.filter (·.1 != o)) h.origins,
    h.members, h.ended, h.endedByHost, h.shared, h.hostDone, h.ends⟩

theorem setStrand (F : StrandMap g k f) (st : Strand P) : Reading g f (m.setStrand st) (n.setStrand (f st)) := by
  refine ⟨h.store, h.live, h.objects, ?_, h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared,
    h.hostDone, h.ends⟩
  show n.strands.map (fun x => if x.id == (f st).id then f st else x) =
    (m.strands.map fun x => if x.id == st.id then st else x).map f
  rw [h.strands, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show (if (f x).id == (f st).id then f st else f x) = f (if x.id == st.id then st else x)
  rw [F.id x, F.id st]
  cases x.id == st.id <;> rfl

theorem commits (es : List Effect) : Reading g f (commit m es) (commit n es) :=
  ⟨h.store, h.live, h.objects, h.strands, h.walks, h.origins, h.members, h.ended, h.endedByHost,
    congrArg (· + es.count .shared) h.shared, congrArg (· + es.count .host) h.hostDone,
    congrArg (· + es.count .ending) h.ends⟩

theorem bind (R : Names g) {act : ActId} (fix : Fixed g act) (args : List (String × Held)) :
    Reading g f { m with store := bindArgs m.store act args }
      { n with store := bindArgs n.store act (args.map fun x => (x.1, x.2.renamed g)) } :=
  ⟨(congrArg (fun s => bindArgs s act (args.map fun x => (x.1, x.2.renamed g))) h.store).trans
      (bind_renamed R fix args m.store),
    h.live.bind R fix args, h.objects, h.strands, h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared,
    h.hostDone, h.ends⟩

theorem drop (R : Names g) {act : ActId} (fix : Fixed g act) :
    Reading g f (m.dropActivation act) (n.dropActivation act) :=
  ⟨(congrArg (fun s : Store => s.dropActivation act) h.store).trans (drop_renamed R fix m.store),
    h.live.drop R fix, h.objects, h.strands, h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared,
    h.hostDone, h.ends⟩

/-! ### Operations on objects -/

theorem write (R : Names g) {hs : List ObjId} {d : Place} {v : Held} (ok : lifecycleWrite m y hs d v = .ok m') :
    ∃ n', lifecycleWrite n y' hs (d.renamed g) (v.renamed g) = .ok n' ∧ Reading g f m' n' := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t def_ put
  cases ok
  have def' : Access.defined { kind := .write, place := d.renamed g } n.store hs = true :=
    (h.defined R { kind := .write, place := d } hs).trans def_
  have put' : n.store.put (d.renamed g) (some (v.renamed g)) = some (t.renamed g) := h.put R put
  exact ⟨_, by simp only [lifecycleWrite, def', put'], (h.edit (FrameStep.put_acts put)).emit y y'
    (EvKind.ofWrite { kind := .write, place := d } d v)
    (EvKind.ofWrite { kind := .write, place := d.renamed g } (d.renamed g) (v.renamed g))⟩

omit h in
theorem writes (R : Names g) {hs : List ObjId} : ∀ {ps : List (Place × Held)} {m m' : Machine P} {n : Machine Q},
    Reading g f m n → writePairs m y hs ps = .ok m' →
      ∃ n', writePairs n y' hs (ps.map fun x => (x.1.renamed g, x.2.renamed g)) = .ok n' ∧ Reading g f m' n'
  | [], _, _, n, h, ok => by
    rw [writePairs] at ok
    cases ok
    exact ⟨n, by rw [List.map_nil, writePairs], h⟩
  | (q, v) :: ps, m, m', n, h, ok => by
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨n₁, e₁, h₁⟩ := h.write (y' := y') R first
    obtain ⟨n₂, e₂, h₂⟩ := writes R h₁ ok
    exact ⟨n₂, by rw [List.map_cons, writePairs, e₁]; exact e₂, h₂⟩

theorem create (R : Names g) {hs : List ObjId} {o : ObjId} {kind : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {d : Place} (ok : Kernel.create m y hs o kind w v d = .ok m') :
    ∃ n', Kernel.create n y' hs o kind w v (d.renamed g) = .ok n' ∧ Reading g f m' n' := by
  have root := m.store.setRoot_renamed R.inj (kind.root o) (some (.owned v))
  rw [R.object] at root
  have more : Reading g f
      { m with store := m.store.setRoot (kind.root o) (some (.owned v)),
               objects := m.objects ++ [(o, { kind, handles := 1 })], walks := m.walks ++ [(o, w)] }
      { n with store := n.store.setRoot (kind.root o) (some (.owned v)),
               objects := n.objects ++ [(o, { kind, handles := 1 })], walks := n.walks ++ [(o, w)] } :=
    ⟨(congrArg (fun s : Store => s.setRoot (kind.root o) (some (.owned v))) h.store).trans root,
      h.live.same (FrameStep.setRoot_acts _ _ _), congrArg (· ++ [(o, { kind, handles := 1 })]) h.objects, h.strands,
      congrArg (· ++ [(o, w)]) h.walks, h.origins, h.members, h.ended, h.endedByHost, h.shared, h.hostDone, h.ends⟩
  exact (more.emit y y' [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]
    [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]).write R (v := .owned (.handle o)) ok

theorem share (R : Names g) {hs : List ObjId} {o : ObjId} {d : Place} (ok : Kernel.share m y hs o d = .ok m') :
    ∃ n', Kernel.share n y' hs o (d.renamed g) = .ok n' ∧ Reading g f m' n' := by
  cases found : m.obj? o with
  | none => simp [Kernel.share, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    simp only [Kernel.share, found] at ok
    simp only [Kernel.share, found']
    split at ok <;> try contradiction
    rename_i some_
    rw [ite_eq_left some_]
    exact ((h.setObj o { ob with handles := ob.handles + 1 }).emit y y' [.share o] [.share o]).write R
      (v := .owned (.handle o)) ok

theorem begin {o : ObjId} (ok : beginStatement m y o = .ok m') :
    ∃ n', beginStatement n y' o = .ok n' ∧ Reading g f m' n' := by
  cases found : m.obj? o with
  | none => simp [beginStatement, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    simp only [beginStatement, found] at ok
    simp only [beginStatement, found']
    split at ok <;> try contradiction
    rename_i some_
    cases ok
    exact ⟨_, ite_eq_left some_,
      (h.setObj o { ob with handles := ob.handles + 1 }).emit y y' [.atomicBegin o] [.atomicBegin o]⟩

omit h in
theorem begins : ∀ {os : List ObjId} {m m' : Machine P} {n : Machine Q}, Reading g f m n →
    beginStatements m y os = .ok m' → ∃ n', beginStatements n y' os = .ok n' ∧ Reading g f m' n'
  | [], _, _, n, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, m', n, h, ok => by
    rw [beginStatements] at ok
    split at ok <;> try contradiction
    rename_i first
    obtain ⟨n₁, e₁, h₁⟩ := h.begin (y' := y') first
    obtain ⟨n₂, e₂, h₂⟩ := begins h₁ ok
    exact ⟨n₂, by rw [beginStatements, e₁]; exact e₂, h₂⟩

theorem endOne {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endHandle m y o r = .ok (m', ps)) :
    ∃ n', endHandle n y' o (r.map (Place.renamed g)) = .ok (n', ps.map (Pending.renamed g)) ∧
      Reading g f m' n' := by
  cases found : m.obj? o with
  | none => simp [endHandle, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    have next := (h.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit y y'
      [.handleEnd o] [.handleEnd o]
    have ends : (if ob.kind == .shared then r.map (Place.renamed g) else none) =
        (if ob.kind == .shared then r else none).map (Place.renamed g) := by
      cases ob.kind == .shared <;> rfl
    simp only [endHandle, found] at ok
    simp only [endHandle, found']
    split at ok <;> try contradiction
    rename_i some_
    rw [ite_eq_right some_]
    split at ok
    · rename_i last
      cases ok
      exact ⟨_, (ite_eq_left last).trans (congrArg (fun z => Except.ok (_, [Pending.endOfLife o z])) ends), next⟩
    · rename_i more
      cases ok
      exact ⟨_, ite_eq_right more, next⟩

omit h in
theorem endMany : ∀ {os : List ObjId} {m m' : Machine P} {n : Machine Q} {ps : List Pending}, Reading g f m n →
    endHandles m y os = .ok (m', ps) →
      ∃ n', endHandles n y' os = .ok (n', ps.map (Pending.renamed g)) ∧ Reading g f m' n'
  | [], _, _, n, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, m', n, ps, h, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.endOne (y' := y') first
    obtain ⟨n₂, e₂, h₂⟩ := endMany h₁ rest
    rw [Option.map_none] at e₁
    exact ⟨n₂, by simp only [endHandles, e₁, e₂, List.map_append], h₂⟩

omit h in
theorem complete : ∀ {os : List ObjId} {m m' : Machine P} {n : Machine Q} {ps : List Pending}, Reading g f m n →
    completeStatement m y os = .ok (m', ps) →
      ∃ n', completeStatement n y' os = .ok (n', ps.map (Pending.renamed g)) ∧ Reading g f m' n'
  | [], _, _, n, _, h, ok => by cases ok; exact ⟨n, rfl, h⟩
  | o :: os, m, m', n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := (h.emit y y' [.atomicEnd o] [.atomicEnd o]).endOne (y' := y') first
    obtain ⟨n₂, e₂, h₂⟩ := complete h₁ rest
    rw [Option.map_none] at e₁
    exact ⟨n₂, by simp only [completeStatement, e₁, e₂, List.map_append], h₂⟩

theorem close (R : Names g) {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (m', ps)) :
    ∃ n', Kernel.close n y' hs (p.renamed g) (d.renamed g) = .ok (n', ps.map (Pending.renamed g)) ∧
      Reading g f m' n' := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i o t def_ adm held put
  have def' : Access.defined { kind := .consume, place := p.renamed g } n.store hs = true :=
    (h.defined R { kind := .consume, place := p } hs).trans def_
  have adm' : Access.admitted { kind := .write, place := d.renamed g } hs = true :=
    (R.map.admitted { kind := .write, place := d } hs).trans adm
  have held' : n.store.get? (p.renamed g) = some (.owned (.handle o)) := h.get R held
  have put' : n.store.put (p.renamed g) none = some (t.renamed g) := h.put R (w := none) put
  obtain ⟨n', e, next⟩ := ((h.edit (FrameStep.put_acts put)).emit y y'
    [.access { kind := .consume, place := p }, .close o]
    [.access { kind := .consume, place := p.renamed g }, .close o]).endOne (y' := y') ok
  refine ⟨n', ?_, next⟩
  simp only [Kernel.close, def', adm', held', put']
  exact e

theorem release (R : Names g) {w : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release w m y p = .ok (m', ps)) :
    ∃ n', Kernel.release w n y' (p.renamed g) = .ok (n', ps.map (Pending.renamed g)) ∧ Reading g f m' n' := by
  simp only [Kernel.release] at ok
  split at ok <;> try contradiction
  rename_i x t held put
  have put' : n.store.put (p.renamed g) none = some (t.renamed g) := h.put R (w := none) put
  have base := (h.edit (FrameStep.put_acts put)).emit y y' [.access { kind := .consume, place := p }]
    [.access { kind := .consume, place := p.renamed g }]
  cases x with
  | owned v =>
    have held' : n.store.get? (p.renamed g) = some (.owned v) := h.get R held
    simp only at ok
    simp only [Kernel.release, held', put']
    split at ok
    · rename_i none_
      rw [ite_eq_left none_]
      exact endMany base ok
    · rename_i some_
      rw [ite_eq_right some_]
      exact endMany (base.emit y y' [.free v.allocations] [.free v.allocations]) ok
  | ref q ks =>
    have held' : n.store.get? (p.renamed g) = some ((Held.ref q ks).renamed g) := h.get R held
    cases ok
    exact ⟨_, by simp only [Kernel.release, held', put', Held.renamed, List.map_nil], base⟩
  | range b es ks =>
    have held' : n.store.get? (p.renamed g) = some ((Held.range b es ks).renamed g) := h.get R held
    cases ok
    exact ⟨_, by simp only [Kernel.release, held', put', Held.renamed, List.map_nil], base⟩

end Reading

/-- The end of life of an object whose state a close receives, after its
record. -/
private def received (m : Machine P) (s : StrandId) (root : Root) (r : Place) :
    Except String (Machine P × List Pending) :=
  if !m.store.placeExists r then .error "a close whose place does not exist" else
  match m.store.get? ⟨root, []⟩ with
  | none => .error "the end of life of an object whose root holds no value"
  | some state =>
    match (m.store.setRoot root none).put r (some state.received) with
    | none => .error "a close whose place names no part"
    | some store =>
      .ok (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := r }], [])

private theorem life_received {o : ObjId} {ob : Obj} (d : Place) (found : m.obj? o = some ob)
    (alive : ob.live = true) :
    endOfLife m y o (some d) =
      received ((m.setObj o { ob with live := false }).emit y [.endOfLife o true]) y (ob.kind.root o) d := by
  unfold endOfLife received
  rw [found]
  show (if (!ob.live) = true then _ else _) = _
  rw [ite_eq_right (by rw [alive]; decide)]
  rfl

theorem received_renamed (v : Held) : (v.renamed g).received = v.received.renamed g := by
  cases v <;> rfl

private theorem Reading.received (h : Reading g f m n) (R : Names g) {root : Root} (fix : g root = root) {d : Place}
    {ps : List Pending} (ok : NamedSteps.received m y root d = .ok (m', ps)) :
    ∃ n', NamedSteps.received n y' root (d.renamed g) = .ok (n', ps.map (Pending.renamed g)) ∧
      Reading g f m' n' := by
  unfold NamedSteps.received at ok ⊢
  split at ok <;> try contradiction
  rename_i there
  split at ok <;> try contradiction
  rename_i state held
  split at ok <;> try contradiction
  rename_i t put
  cases ok
  have there' : (!n.store.placeExists (d.renamed g)) = (!m.store.placeExists d) :=
    congrArg (!·) ((h.names R).placeExists d)
  have held' : n.store.get? ⟨root, []⟩ = some (state.renamed g) := by
    have at_ := h.get R held
    rw [show (⟨root, []⟩ : Place).renamed g = ⟨root, []⟩ from congrArg (Place.mk · []) fix] at at_
    exact at_
  have gone : n.store.setRoot root none = (m.store.setRoot root none).renamed g := by
    have e := m.store.setRoot_renamed R.inj root none
    rw [fix] at e
    rw [h.store]
    exact e
  have put' : (n.store.setRoot root none).put (d.renamed g) (some (state.renamed g).received) =
      some (t.renamed g) := by
    rw [gone, received_renamed]
    exact (Store.put_renamed R.inj _ d (some state.received)).trans (congrArg (Option.map (Store.renamed g)) put)
  rw [there', ite_eq_right there]
  simp only [held', put']
  exact ⟨_, rfl, (h.edit ((FrameStep.put_acts put).trans (FrameStep.setRoot_acts _ _ _))).emit y y'
    [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := d }]
    [.access { kind := .consume, place := ⟨root, []⟩ }, .access { kind := .write, place := d.renamed g }]⟩

theorem Reading.life (h : Reading g f m n) (R : Names g) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m y o r = .ok (m', ps)) :
    ∃ n', endOfLife n y' o (r.map (Place.renamed g)) = .ok (n', ps.map (Pending.renamed g)) ∧
      Reading g f m' n' := by
  cases found : m.obj? o with
  | none => simp [endOfLife, found] at ok
  | some ob =>
    have found' := (h.obj o).trans found
    have alive : ob.live = true := by
      cases live : ob.live with
      | true => rfl
      | false => cases r <;> simp [endOfLife, found, live] at ok
    cases r with
    | none =>
      have base := (h.setObj o { ob with live := false }).emit y y' [.endOfLife o false] [.endOfLife o false]
      have walks := base.walk o
      simp only [endOfLife, found, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at ok
      simp only [Option.map_none, endOfLife, found', alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none]
      rw [walks]
      split at ok <;> try contradiction
      rename_i w walk
      cases ok
      refine ⟨_, ?_, base⟩
      exact congrArg (fun z => Except.ok (_, [Pending.release ⟨z, []⟩ w])) (R.object ob.kind o).symm
    | some d =>
      rw [life_received d found alive] at ok
      obtain ⟨n', e, next⟩ := ((h.setObj o { ob with live := false }).emit y y' [.endOfLife o true]
        [.endOfLife o true]).received (y' := y') R (R.object ob.kind o) ok
      exact ⟨n', (life_received (d.renamed g) found' alive).trans e, next⟩

/-! ## The steps a strand owes -/

theorem StrandMap.completed_eq (F : StrandMap g k f) (st : Strand P) : (f st).completed = st.completed :=
  congrArg Strand.completed (F.completed st st.completed)

theorem StrandMap.pending_eq (F : StrandMap g k f) (st : Strand P) :
    (f st).pending = st.pending.map (Pending.renamed g) :=
  congrArg Strand.pending (F.pending st st.pending)

theorem StrandMap.frames_eq (F : StrandMap g k f) (st : Strand P) : (f st).frames = k st.frames :=
  congrArg Strand.frames (F.frames st st.frames)

private theorem ends_renamed (v : Held) (walk : Owned → List ObjId) :
    (match some (v.renamed g) with
      | some (.owned v) => (walk v).map Effect.handleEnd
      | _ => []) =
    match some v with
      | some (.owned v) => (walk v).map Effect.handleEnd
      | _ => [] := by
  cases v <;> rfl

/-- A release, an end of life or the end of a replaced activation is the same
step under the other names. -/
theorem Reading.owed (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {st : Strand P} {p : Pending}
    {es : List Effect} (fixed : ∀ act, p = .drop act → Fixed g act) (ok : pendingStep m st p = .next m' es) :
    ∃ n', pendingStep n (f st) (p.renamed g) = .next n' es ∧ Reading g f m' n' := by
  have more : ∀ (m₁ : Machine P) (n₁ : Machine Q) (ps : List Pending), Reading g f m₁ n₁ →
      Reading g f (m₁.setStrand { st with pending := ps ++ st.pending })
        (n₁.setStrand { f st with pending := ps.map (Pending.renamed g) ++ (f st).pending }) := by
    intro m₁ n₁ ps next
    have same := next.setStrand F { st with pending := ps ++ st.pending }
    rw [F.pending, List.map_append, ← F.pending_eq] at same
    exact same
  cases p with
  | release p walk =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m₁ ps first
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.release (y' := (f st).id) R first
    cases held : m.store.get? p with
    | none => simp [Kernel.release, held] at first
    | some v =>
      refine ⟨_, ?_, more m₁ n₁ ps h₁⟩
      simp only [Pending.renamed, pendingStep, e₁, h.get R held]
      exact congrArg (StrandStep.next _) (ends_renamed v walk)
  | endOfLife o r =>
    simp only [pendingStep] at ok
    split at ok <;> try contradiction
    rename_i m₁ ps first
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := h.life (y' := (f st).id) R first
    exact ⟨_, by simp only [Pending.renamed, pendingStep, e₁], more m₁ n₁ ps h₁⟩
  | drop act =>
    have fix := fixed act rfl
    have work : (n.store.activation act).any Held.releaseWork = (m.store.activation act).any Held.releaseWork := by
      rw [h.store]
      exact activation_work R fix m.store
    have done : ((f st).completed || ((f st).frames.isEmpty && (f st).pending.isEmpty)) =
        (st.completed || (st.frames.isEmpty && st.pending.isEmpty)) := by
      rw [F.completed_eq, F.frames_eq, F.empty, F.pending_eq]
      cases st.pending <;> rfl
    simp only [pendingStep] at ok
    simp only [Pending.renamed, pendingStep]
    rw [work, done]
    split at ok <;> try contradiction
    rename_i light
    cases ok
    rw [ite_eq_right light]
    refine ⟨_, rfl, ?_⟩
    have same := ((h.emit st.id (f st).id (activationEnd m act) (activationEnd n act)).drop R fix).setStrand F
      { st with completed := st.completed || (st.frames.isEmpty && st.pending.isEmpty) }
    rw [F.completed st (st.completed || (st.frames.isEmpty && st.pending.isEmpty))] at same
    exact same

#print axioms Reading.owed

/-! ## The controls of a row

The caller gives the frames after the step in both readings. A strand that
accumulates into no copy reaches each place as its row names it. -/

section Controls

variable {env env' : Env} {st : Strand P} {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)}
  {xs xs' : List Access} {es es' : List Effect}

theorem StrandMap.writes (F : StrandMap g k f) (st : Strand P) : (f st).writes = st.writes :=
  congrArg StrandReach.writeHolding (F.reach st)

theorem StrandMap.reached (F : StrandMap g k f) (straight : st.redirect = []) (p : Place) :
    (f st).reached (p.renamed g) = (st.reached p).renamed g := by
  rw [Strand.reached_nil ((F.redirect st).trans straight), Strand.reached_nil straight]

/-- The step leaves the strand with the frames given in both readings. -/
theorem Reading.setFrames (h : Reading g f m n) (F : StrandMap g k f) {fs : List (Frame P)} {fs' : List (Frame Q)}
    (stack : k fs = fs') :
    Reading g f (m.setStrand { st with frames := fs }) (n.setStrand { f st with frames := fs' }) := by
  have same := h.setStrand F { st with frames := fs }
  rw [F.frames st fs, stack] at same
  exact same

theorem Reading.goto (h : Reading g f m n) (F : StrandMap g k f) {next : P} {next' : Q}
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.goto next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.goto next') xs' es = .next n' es' ∧ Reading g f m' n' := by
  simp only [applyControl] at ok ⊢
  cases ok
  exact ⟨_, rfl, h.setFrames F stack⟩

theorem Reading.call (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {entry resume : P}
    {entry' resume' : Q} {args : List (String × Held)} {dests : List Place} (origin : b.origin = a.origin)
    (fix : Fixed g (a.origin, (m.counts a.origin).acts))
    (stack : k ({ point := entry, act := (a.origin, (m.counts a.origin).acts), dests, origin := a.origin } ::
        { a with point := resume } :: as) =
      { point := entry', act := (a.origin, (m.counts a.origin).acts), dests := dests.map (Place.renamed g),
        origin := a.origin } :: { b with point := resume' } :: bs)
    (ok : applyControl env m st a as (.call entry args dests resume) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs
        (.call entry' (args.map fun x => (x.1, x.2.renamed g)) (dests.map (Place.renamed g)) resume') xs' es =
          .next n' es' ∧ Reading g f m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  simp only [applyControl, h.counts] at ok ⊢
  cases ok
  exact ⟨_, rfl, (((h.bind R fix args).emit st.id (f st).id _ _).setCounts a.origin _).setFrames F stack⟩

theorem zip_renamed : ∀ (ps : List Place) (vs : List Held),
    (ps.map (Place.renamed g)).zip (vs.map (Held.renamed g)) =
      (ps.zip vs).map fun x => (x.1.renamed g, x.2.renamed g)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => congrArg ((p.renamed g, v.renamed g) :: ·) (zip_renamed ps vs)

/-- What the host gives for call `c` of origin `o`, which writes at `n` places, is
the same under the other names: its outcome, and the value for each place. -/
structure Delivers (g : Root → Root) (env env' : Env) (o : StrandId) (c n : Nat) : Prop where
  outcome : env'.inputs.hostOutcome o c = (env.inputs.hostOutcome o c).renamed g
  written : ∀ i < n, (env'.inputs.hostWrites o c)[i]? = ((env.inputs.hostWrites o c)[i]?).map (Held.renamed g)

/-- A host gives values alone [HOST-3, REF-3], and a value has one name. -/
theorem Delivers.ofValues {env env' : Env} (same : env'.inputs = env.inputs) {o : StrandId} {c : Nat}
    {writes : List Place} (values : env.inputs.hostValues o c writes = true) :
    Delivers g env env' o c writes.length := by
  have plain : ∀ v : Held, v.targets.isNone = true → v.renamed g = v := fun v none_ => by
    cases v with
    | owned _ => rfl
    | ref _ _ => cases none_
    | range _ _ _ => cases none_
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp values
  refine ⟨by rw [same, plain _ first], fun i lt => ?_⟩
  rw [same]
  cases given : (env.inputs.hostWrites o c)[i]? with
  | none => rfl
  | some v =>
    have mem : (writes[i], v) ∈ writes.zip (env.inputs.hostWrites o c) := by
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem lt, given⟩
    exact congrArg some (plain v (List.all_eq_true.mp rest _ mem)).symm

theorem zip_delivered : ∀ (ps : List Place) (vs us : List Held),
    (∀ i < ps.length, us[i]? = (vs[i]?).map (Held.renamed g)) →
    (ps.map (Place.renamed g)).zip us = (ps.zip vs).map fun x => (x.1.renamed g, x.2.renamed g)
  | [], _, _, _ => rfl
  | p :: ps, vs, us, same => by
    have first := same 0 (Nat.zero_lt_succ _)
    cases vs with
    | nil =>
      cases us with
      | nil => rfl
      | cons _ _ => cases first
    | cons v vs =>
      cases us with
      | nil => cases first
      | cons u us =>
        have rest := zip_delivered ps vs us fun i lt => same (i + 1) (Nat.succ_lt_succ lt)
        cases Option.some.inj first
        exact congrArg ((p.renamed g, v.renamed g) :: ·) rest

private theorem results_renamed (ps : List Place) (vs : List Owned) :
    (ps.map (Place.renamed g)).zip (vs.map Held.owned) =
      (ps.zip (vs.map Held.owned)).map fun x => (x.1.renamed g, x.2.renamed g) := by
  rw [← zip_renamed, List.map_map]
  rfl

/-- A return to the frame below, whose bindings are written under their own
names. -/
theorem Reading.ret (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {results : List Owned}
    {c : Frame P} {cs : List (Frame P)} {d : Frame Q} {ds : List (Frame Q)} (straight : st.redirect = [])
    (act : b.act = a.act) (fix : Fixed g a.act) (children : b.children.isEmpty = a.children.isEmpty)
    (dests : b.dests = a.dests.map (Place.renamed g)) (stack : k (c :: cs) = d :: ds)
    (ok : applyControl env m st a (c :: cs) (.ret results) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b (d :: ds) (.ret results) xs' es = .next n' es' ∧ Reading g f m' n' := by
  have none_ : b.dests.isEmpty = a.dests.isEmpty := by
    rw [dests]
    cases a.dests <;> rfl
  have length : b.dests.length = a.dests.length := by rw [dests, List.length_map]
  have work : (n.store.held b.act ((f st).redirect.map (·.2))).any Held.releaseWork =
      (m.store.held a.act (st.redirect.map (·.2))).any Held.releaseWork := by
    rw [F.redirect, straight, act]
    show (n.store.held a.act []).any _ = (m.store.held a.act []).any _
    rw [held_plain, held_plain, h.store]
    exact activation_work R fix m.store
  have places : b.dests.map (f st).reached = (a.dests.map st.reached).map (Place.renamed g) := by
    rw [dests, List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => F.reached straight p
  have pairs : (if (!a.dests.isEmpty) = true then (b.dests.map (f st).reached).zip (results.map Held.owned) else []) =
      (if (!a.dests.isEmpty) = true then (a.dests.map st.reached).zip (results.map Held.owned) else []).map
        fun x => (x.1.renamed g, x.2.renamed g) := by
    rw [places, results_renamed]
    cases (!a.dests.isEmpty) <;> rfl
  simp only [applyControl] at ok ⊢
  rw [children]
  by_cases joined : (!a.children.isEmpty) = true
  · rw [ite_eq_left joined] at ok
    cases ok
  rw [ite_eq_right joined] at ok ⊢
  simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok ⊢
  rw [none_, length, work, pairs]
  by_cases each : (!a.dests.isEmpty && results.length != a.dests.length) = true
  · rw [ite_eq_left each] at ok
    cases ok
  rw [ite_eq_right each] at ok ⊢
  by_cases kept : (m.store.held a.act (st.redirect.map (·.2))).any Held.releaseWork = true
  · rw [ite_eq_left kept] at ok
    cases ok
  rw [ite_eq_right kept] at ok ⊢
  by_cases received : (!!a.dests.isEmpty && results.any Owned.releaseWork) = true
  · rw [ite_eq_left received] at ok
    cases ok
  rw [ite_eq_right received] at ok ⊢
  split at ok <;> try contradiction
  rename_i m₁ writes
  cases ok
  have base := (h.emit st.id (f st).id (activationEnd m a.act) (activationEnd n b.act)).drop R fix
  rw [← act] at base
  obtain ⟨n₁, e₁, h₁⟩ := Reading.writes (y' := (f st).id) R base (by rw [act]; exact writes)
  rw [F.writes, e₁]
  exact ⟨_, rfl, h₁.setFrames F stack⟩

theorem Reading.creates (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {kind : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : P} {next' : Q} (straight : st.redirect = [])
    (origin : b.origin = a.origin) (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.create kind walk v dest next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.create kind walk v (dest.renamed g) next') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  simp only [applyControl, h.counts] at ok ⊢
  split at ok <;> try contradiction
  rename_i m₁ first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := h.create (y' := (f st).id) R first
  rw [F.writes, F.reached straight]
  simp only [e₁]
  exact ⟨_, rfl, (h₁.setCounts a.origin _).setFrames F stack⟩

theorem Reading.shares (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {o : ObjId} {dest : Place}
    {next : P} {next' : Q} (straight : st.redirect = [])
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.share o dest next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.share o (dest.renamed g) next') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  simp only [applyControl] at ok ⊢
  split at ok <;> try contradiction
  rename_i m₁ first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := h.share (y' := (f st).id) R first
  rw [F.writes, F.reached straight]
  simp only [e₁]
  exact ⟨_, rfl, h₁.setFrames F stack⟩

/-- The step leaves the strand with the frames and the debts given in both
readings. -/
theorem Reading.setOwing (h : Reading g f m n) (F : StrandMap g k f) {fs : List (Frame P)} {fs' : List (Frame Q)}
    {ps ps' : List Pending} (stack : k fs = fs') (owed : ps.map (Pending.renamed g) = ps') :
    Reading g f (m.setStrand { st with frames := fs, pending := ps })
      (n.setStrand { f st with frames := fs', pending := ps' }) := by
  have same := h.setStrand F { st with frames := fs, pending := ps }
  have read : f { st with frames := fs, pending := ps } = { f st with frames := fs', pending := ps' } :=
    (F.pending { st with frames := fs } ps).trans (by rw [F.frames st fs, stack, owed])
  rw [read] at same
  exact same

/-- The releases a step adds, each at the place the strand reaches. -/
private theorem releases_renamed (F : StrandMap g k f) (straight : st.redirect = [])
    (rel : List (Place × (Owned → List ObjId))) :
    ((rel.map fun x => (st.reached x.1, x.2)).map fun x => Pending.release x.1 x.2).map (Pending.renamed g) =
      ((rel.map fun x => (x.1.renamed g, x.2)).map fun x => ((f st).reached x.1, x.2)).map
        fun x => Pending.release x.1 x.2 := by
  rw [List.map_map, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  show Pending.release ((st.reached x.1).renamed g) x.2 = Pending.release ((f st).reached (x.1.renamed g)) x.2
  rw [F.reached straight]

private theorem releases_admitted (R : Names g) (F : StrandMap g k f) (straight : st.redirect = [])
    (rel : List (Place × (Owned → List ObjId))) :
    (((rel.map fun x => (x.1.renamed g, x.2)).map fun x => ((f st).reached x.1, x.2)).all fun x =>
        ({ kind := .consume, place := x.1 } : Access).admitted (f st).writes) =
      (rel.map fun x => (st.reached x.1, x.2)).all fun x =>
        ({ kind := .consume, place := x.1 } : Access).admitted st.writes := by
  rw [List.all_map, List.all_map, List.all_map]
  refine congrArg (List.all rel) (funext fun x => ?_)
  show ({ kind := .consume, place := (f st).reached (x.1.renamed g) } : Access).admitted (f st).writes =
    ({ kind := .consume, place := st.reached x.1 } : Access).admitted st.writes
  rw [F.reached straight, F.writes]
  exact R.map.admitted { kind := .consume, place := st.reached x.1 } st.writes

/-- A transfer to a new activation in place of the running one. -/
theorem Reading.tail (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {entry : P} {entry' : Q}
    {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} (straight : st.redirect = [])
    (origin : b.origin = a.origin) (act : b.act = a.act) (children : b.children.isEmpty = a.children.isEmpty)
    (fix : Fixed g (a.origin, (m.counts a.origin).acts))
    (stack : k (
        { point := entry, act := (a.origin, (m.counts a.origin).acts), dests := a.dests, origin := a.origin } :: as) =
      { point := entry', act := (a.origin, (m.counts a.origin).acts), dests := b.dests, origin := a.origin } :: bs)
    (ok : applyControl env m st a as (.tail entry args rel) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.tail entry' (args.map fun x => (x.1, x.2.renamed g))
        (rel.map fun x => (x.1.renamed g, x.2))) xs' es = .next n' es' ∧ Reading g f m' n' := by
  have owed : (st.pending ++ ((rel.map fun x => (st.reached x.1, x.2)).map fun x => Pending.release x.1 x.2) ++
        [Pending.drop a.act]).map (Pending.renamed g) =
      (f st).pending ++ (((rel.map fun x => (x.1.renamed g, x.2)).map fun x => ((f st).reached x.1, x.2)).map
        fun x => Pending.release x.1 x.2) ++ [Pending.drop a.act] := by
    rw [List.map_append, List.map_append, releases_renamed F straight, F.pending_eq]
    rfl
  have admitted := congrArg (!·) (releases_admitted R F straight rel)
  simp only [applyControl] at ok ⊢
  rw [children, origin, act, h.counts]
  split at ok
  · cases ok
  rename_i joined
  split at ok
  · cases ok
  rename_i admits
  cases ok
  exact ⟨_, (ite_eq_right joined).trans (ite_eq_right fun no => admits (admitted.symm.trans no)),
    (((h.bind R fix args).emit st.id (f st).id _ _).setCounts a.origin _).setOwing F stack owed⟩

/-- The end of a block's bindings, with the releases it leaves. -/
theorem Reading.scopeExit (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {next : P} {next' : Q} (straight : st.redirect = [])
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.scopeExit ends rel next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.scopeExit ends (rel.map fun x => (x.1.renamed g, x.2)) next') xs' es =
      .next n' es' ∧ Reading g f m' n' := by
  have owed : (st.pending ++ ((rel.map fun x => (st.reached x.1, x.2)).map fun x =>
        Pending.release x.1 x.2)).map (Pending.renamed g) =
      (f st).pending ++ (((rel.map fun x => (x.1.renamed g, x.2)).map fun x => ((f st).reached x.1, x.2)).map
        fun x => Pending.release x.1 x.2) := by
    rw [List.map_append, releases_renamed F straight, F.pending_eq]
  have admitted := releases_admitted R F straight rel
  simp only [applyControl] at ok ⊢
  split at ok
  · rename_i admits
    cases ok
    refine ⟨_, ite_eq_left (admitted.trans admits), Reading.setOwing ?_ F stack owed⟩
    cases ends with
    | nil => exact h
    | cons x xs => exact h.emit st.id (f st).id _ _
  · cases ok

private theorem closing_renamed (v : Option Held) :
    (match v.map (Held.renamed g) with
      | some (.owned (.handle h)) => [Effect.shared, Effect.handleEnd h]
      | _ => []) =
    match v with
      | some (.owned (.handle h)) => [Effect.shared, Effect.handleEnd h]
      | _ => [] := by
  cases v with
  | none => rfl
  | some v => cases v <;> rfl

theorem Reading.closes (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {handle dest : Place}
    {next : P} {next' : Q} (straight : st.redirect = [])
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.close handle dest next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.close (handle.renamed g) (dest.renamed g) next') xs' es =
      .next n' es' ∧ Reading g f m' n' := by
  simp only [applyControl] at ok ⊢
  split at ok <;> try contradiction
  rename_i m₁ ps first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := h.close (y' := (f st).id) R first
  have owed : (ps ++ st.pending).map (Pending.renamed g) = ps.map (Pending.renamed g) ++ (f st).pending := by
    rw [List.map_append, F.pending_eq]
  rw [F.writes, F.reached straight, F.reached straight]
  simp only [e₁]
  refine ⟨_, ?_, h₁.setOwing F stack owed⟩
  have held : n.store.get? ((st.reached handle).renamed g) = (m.store.get? (st.reached handle)).map (Held.renamed g) :=
    (h.names R).get (st.reached handle)
  rw [held]
  exact congrArg (fun z => StrandStep.next _ (es ++ z)) (closing_renamed (m.store.get? (st.reached handle)))

/-- A host call that completes at once. What the host gives is the same in
both, in the names of each. -/
theorem Reading.hosts (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {fn : HostFn}
    {args : List Owned} {dest : Place} {writes : List Place} {next : P} {next' : Q}
    (straight : st.redirect = []) (origin : b.origin = a.origin)
    (gives : Delivers g env env' a.origin (m.counts a.origin).hostCalls writes.length)
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.host fn args false dest writes next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs
        (.host fn args false (dest.renamed g) (writes.map (Place.renamed g)) next') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  have places : (writes.map (Place.renamed g)).map (f st).reached = (writes.map st.reached).map (Place.renamed g) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun p _ => F.reached straight p
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok ⊢
  rw [h.counts, places, zip_delivered (writes.map st.reached) (env.inputs.hostWrites a.origin
      (m.counts a.origin).hostCalls) _ (by rw [List.length_map]; exact gives.written), gives.outcome, F.writes,
    F.reached straight]
  split at ok <;> try contradiction
  rename_i m₁ first
  split at ok <;> try contradiction
  rename_i m₂ second
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := Reading.writes (y' := (f st).id) R
    ((h.setCounts a.origin { m.counts a.origin with hostCalls := (m.counts a.origin).hostCalls + 1 }).emit st.id
      (f st).id _ [.hostNow fn args (m.counts a.origin).hostCalls
        ((env.inputs.hostOutcome a.origin (m.counts a.origin).hostCalls).renamed g)
        ((((writes.map st.reached).zip (env.inputs.hostWrites a.origin (m.counts a.origin).hostCalls)).map
          fun x => (x.1.renamed g, x.2.renamed g)).map Prod.snd) xs']) first
  obtain ⟨n₂, e₂, h₂⟩ := h₁.write (y' := (f st).id) R second
  simp only [e₁, e₂]
  exact ⟨_, rfl, h₂.setFrames F stack⟩

theorem Reading.inputs (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {dest : Place}
    {next : P} {next' : Q} (straight : st.redirect = []) (origin : b.origin = a.origin)
    (given : ∀ o c, env'.inputs.inputValue o c = (env.inputs.inputValue o c).renamed g)
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.input dest next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.input (dest.renamed g) next') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  simp only [applyControl] at ok ⊢
  rw [h.counts, given, F.writes, F.reached straight]
  split at ok <;> try contradiction
  rename_i m₁ first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := h.write (y' := (f st).id) R first
  simp only [e₁]
  exact ⟨_, rfl, (h₁.setCounts a.origin _).setFrames F stack⟩

end Controls

#print axioms Reading.call
#print axioms Reading.ret
#print axioms Reading.creates
#print axioms Reading.shares
#print axioms Reading.tail
#print axioms Reading.scopeExit
#print axioms Reading.closes
#print axioms Reading.hosts
#print axioms Reading.inputs

end NamedSteps
end Kernel
