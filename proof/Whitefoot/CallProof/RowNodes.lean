module

public import Whitefoot.CallProof.RowClimb
public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.CallProof.RowPlaces
public import Whitefoot.PathStands

/-!
# The path of a node that covers an access of its step [EFF-2]

An access that the step of a running frame makes at a place the frame's
activation was passed lies under a path that the frame's node contributes, read
in the machine before the step (`RowPremises.node_here`), or is the write of a
result. The row's accesses do in the store they are made in
(`RowReachedByNodeAt`). That store selects alike but where the same step wrote
before, and what it wrote lies under a path of the node too. `node_covers` reads
a cover of a later store in an earlier one so.

`first_run` says that the activation a call or a start begins runs a row at
once.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the statements of `RowCover.lean`.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

open Joins RowComparison StrandLocal

/-! ## The first row of an activation -/

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- The activation that a call or a start begins first runs a row in the machine
the step leaves. -/
theorem first_run (run : RunTo c env ms p) {j : Nat} (lt : j + 1 < p) {s : StrandId} {st : Strand P} {g : Frame P}
    {act : ActId} (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) {ctl : Control P}
    (row : RowAt c env (ms j) s st g ctl) (tail : ∀ entry args rel, ctl ≠ .tail entry args rel)
    (overlap : ∀ members cells next, ctl ≠ .overlap members cells next) : FirstRuns c env ms j act (j + 1) := by
  have reach := run.started (i := j) (by omega)
  have after := run.started (i := j + 1) (by omega)
  have step : stepAt c env (ms j) (.strand s) = some (ms (j + 1)) := begins.step
  have going : (ms (j + 1)).ended = none := by
    obtain ⟨_, later⟩ := run.2 (j + 1) lt
    exact LateSteps.goingBefore later
  have nd := (FrameReach.struct_reaches after).nd
  obtain ⟨no, _⟩ := begun_fresh begins
  obtain ⟨y, hy, h, hh, act_⟩ := begins.begun
  have old : y ∈ (ms j).strands → False := fun was =>
    no (frame_allocated reach was (mem_framed.mpr ⟨h, hh, act_⟩))
  have runs : y.pending = [] → y.mode = .run → (∃ rest, y.frames = h :: rest) → FirstRuns c env ms j act (j + 1) :=
    fun owes mode frames => ⟨Nat.lt_succ_self j,
      ⟨y.id, y, h, ⟨after, going, strand?_of_nodup nd hy, owes, mode, frames⟩, act_⟩, fun _ _ _ _ gt less => by omega⟩
  rcases step_turn reach step with keep | ⟨x, look, keep | ⟨X, same_id, _, _, turn, all⟩⟩
  · exact (old (keep y hy)).elim
  · exact (old (keep y hy)).elim
  have look : (ms j).strand? s = some x := look
  obtain rfl := Option.some.inj (look.symm.trans begins.running.2.2.1)
  have gone : ∀ h₀ ∈ x.frames, h.act = h₀.act → False := fun h₀ hh₀ e =>
    no (frame_allocated reach (List.mem_of_find?_eq_some look) (mem_framed.mpr ⟨h₀, hh₀, e.symm.trans act_⟩))
  rcases all y hy with rfl | ⟨was, _⟩ | ⟨_, mode, owes, g', frames, _, _, _⟩
  · rcases turn with ⟨f, fs, store, evs, ctl', ran, turn⟩ | turn
    · obtain ⟨⟨_, _, _, owes, mode, rest, frames⟩, store', evs', ran'⟩ := row
      obtain ⟨rfl, rfl⟩ := List.cons.inj (ran.frames.symm.trans frames)
      obtain rfl : ctl' = ctl := by
        have both := ran.row.symm.trans ran'
        cases both
        rfl
      have below : ∀ h₀ ∈ fs, h₀ ∈ x.frames := fun h hh => by rw [ran.frames]; exact List.mem_cons_of_mem _ hh
      have top : f ∈ x.frames := by rw [ran.frames]; exact List.mem_cons_self
      have R := turn.frames
      generalize e : y.frames = L at hh R
      cases R with
      | goes pt kids sub =>
        rcases List.mem_cons.mp hh with rfl | hh
        · exact (gone f top rfl).elim
        · exact (gone h (below h hh) rfl).elim
      | called g pt new dests none_ is =>
        obtain ⟨entry, args, dests', resume, rfl⟩ := is
        obtain ⟨m₂, es, control, done⟩ := ReplaySteps.rowNextOfPlain begins.step look owes mode ran.frames
          ran.row rfl
        have strands := Strands.call_strands control
        rw [ReplaySteps.rowMachine_strands] at strands
        have here : y ∈ m₂.strands := by
          rw [done] at hy
          exact hy
        rw [strands] at here
        rcases set_cases here with made | ⟨was, _⟩
        · refine runs (by rw [made]; exact owes) (by rw [made]; exact mode) ?_
          rcases List.mem_cons.mp hh with rfl | hh
          · exact ⟨_, e⟩
          · rcases List.mem_cons.mp hh with rfl | hh
            · exact (gone f top rfl).elim
            · exact (gone h (below h hh) rfl).elim
        · exact (old was).elim
      | members gs pt each is =>
        obtain ⟨_, _, _, is⟩ := is
        exact (overlap _ _ _ is).elim
      | returned none_ => exact (gone h (below h hh) rfl).elim
      | replaced g new dests none_ is =>
        obtain ⟨_, _, _, is⟩ := is
        exact (tail _ _ _ is).elim
    · rcases turn.frames with same | ⟨f, fs, pt, was, now⟩
      · exact (gone h (same ▸ hh) rfl).elim
      · rw [now] at hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact (gone f (by rw [was]; exact List.mem_cons_self) rfl).elim
        · exact (gone h (by rw [was]; exact List.mem_cons_of_mem _ hh) rfl).elim
  · exact (old was).elim
  · rw [frames] at hh
    obtain rfl := List.mem_singleton.mp hh
    exact runs owes mode ⟨[], frames⟩

end

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {ms : Nat → Machine P} {p : Nat}

/-- At a node that calls and transfers to nothing, a row ends with no transfer and
no run of members. -/
theorem call_control (laid : Laid prog c r) {m : Machine P} {s : StrandId} {st : Strand P}
    {fr : Frame P} {ctl : Control P} (row : RowAt c env m s st fr ctl) {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) (reached : i ∈ reachableVertices b) {site : CallSite}
    (node : (b.node i).callSite? = some site) (stays : ∀ site facts, b.node i ≠ .tail site facts) :
    (∀ entry args rel, ctl ≠ .tail entry args rel) ∧ ∀ members cells next, ctl ≠ .overlap members cells next := by
  obtain ⟨_, store, evs, ran⟩ := row
  rcases (laid.ends fr.act at_.fn at_.body at_.site reached).exec ran with
    ⟨_, _, _, _, _, ⟨_, ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ |
      ⟨_, _, _, _, ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩⟩⟩ | ⟨_, _, _, _, _, is, _⟩ | ⟨_, rfl, _⟩ | ⟨_, none_⟩
  · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · exact (stays _ _ is).elim
  · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · rw [node] at none_
    cases none_

/-! ## A path of a node -/

/-- A path that node `i` contributes covers place `d` in store `S` for frame `fr`
of machine `m`, a write by a written path, each cut of it up to an unknown
descendant, with a last `next` as `free` and a last `last` as `filled`. -/
def NodePath (prog : Prog T K) (r : Realization T P) (m : Machine P) (fr : Frame P) (S : Store) (fn : String) (i : Nat)
    (b : BodyView T) (w : Bool) (d : Place) : Prop :=
  i < b.nodes.length ∧ ∃ y ∈ nodeContributes prog b i, (∃ z, y.path.root = .refParam z) ∧ (w = true → y.write = true) ∧
    (r.states fn i).CoversDuring (r.val m fr) S fr.act (r.targets m fr) w (y.path.upTo (anchorSteps y.path.steps).length) d

omit [TypeSys T] [ContractReads K] [Code C P] in
theorem NodePath.less {m : Machine P} {fr : Frame P} {S : Store} {fn : String} {i : Nat} {b : BodyView T} {v w : Bool}
    {q d : Place} (h : NodePath prog r m fr S fn i b v q) (write : w = true → v = true) (cov : q.covers d = true) :
    NodePath prog r m fr S fn i b w d := by
  obtain ⟨bound, y, mem, root, wr, cover⟩ := h
  exact ⟨bound, y, mem, root, fun k => wr (write k), covers_less write cov cover⟩

/-- Each storage that a path of a node steps through in a later store selects
alike in an earlier one, but for what was touched in between. -/
theorem RowPremises.crossed (R : RowPremises prog c r env ms p) {e q t n : Nat} {S : Store} {s : StrandId} {st : Strand P}
    {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} (le : e ≤ t) (qp : q ≤ p) (lt : t < p)
    (has : (ms e).hasFrame fr.act) (at_S : StoreAt c env ms t n S) (run : RunningFrame c env (ms q) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) {a : CodePath} {l : Loc T} (named : NamedPath prog f b i a) {y : String}
    (root : a.root = .refParam y) (res : (r.states fn i).resolve a = some l) :
    LocAlike (r.states fn i).tc (r.val (ms q) fr) (ms e).store (rootStore (ms q).store S fr.act a) (Touched ms e t n) fr.act
      (r.targets (ms q) fr) l := by
  obtain ⟨plain, parts⟩ := R.parts fn f b i a l at_.fn at_.body named res
  obtain ⟨all, last⟩ := prefix_steps l
  refine ⟨?_, ⟨fun mem => plain (all _ mem), fun s hs => parts s (last s hs), fun k step w here sel => ?_⟩, ?_⟩
  · rw [(R.paths.rooted fn i a l res).trans root]
    obtain ⟨_, es⟩ := a
    cases root
    exact referent_congr ((R.same_entry qp (by omega) (running_has run) has y).trans root_store_entry.symm)
  · refine R.crossing e q t n S s st fr fn i f b a l (.path ⟨l.known.root, l.known.steps.take k⟩) step
      (l.known.steps.drop (k + 1)) w le qp lt has at_S run at_ named res (.inr ?_) sel
    show Loc.path ⟨l.known.root, l.known.steps.take k ++ [step] ++ l.known.steps.drop (k + 1)⟩ = _
    rw [steps_split here]
  · rintro k' t' ss measured rfl
    refine ⟨fun mem => plain (List.mem_append_right _ mem), fun s hs => parts s (last_right hs), fun k step w here sel => ?_⟩
    refine R.crossing e q t n S s st fr fn i f b a _ (.cover k' t' (ss.take k) measured) step (ss.drop (k + 1)) w le qp lt has
      at_S run at_ named res (.inl ?_) sel
    show Loc.cover k' t' (ss.take k ++ [step] ++ ss.drop (k + 1)) measured = _
    rw [steps_split here]

/-- What a path of a node covers in a later store it covers in an earlier one too,
where no write between the two covers the place. -/
theorem RowPremises.node_covers (R : RowPremises prog c r env ms p) {e q t n : Nat} {S : Store} {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} (le : e ≤ t) (qp : q ≤ p)
    (lt : t < p) (has : (ms e).hasFrame fr.act) (at_S : StoreAt c env ms t n S) (run : RunningFrame c env (ms q) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) {X : PathAccess} (mem : X ∈ nodeContributes prog b i) {y : String}
    (root : X.path.root = .refParam y) {w : Bool} {d : Place} (during : Bool) {N : Nat}
    (h : ∀ m ≤ N, ∃ l ∈ (r.states fn i).reached w (X.path.upTo m),
      Hit (r.states fn i).tc (r.val (ms q) fr) (rootStore (ms q).store S fr.act X.path) fr.act (r.targets (ms q) fr) w d
        (if during then l.duringCall else l)) (untouched : ¬ Touched ms e t n d) :
    (r.states fn i).CoversDuring (r.val (ms q) fr) (ms e).store fr.act (r.targets (ms q) fr) w (X.path.upTo N) d := by
  intro m lem
  have lem : m ≤ (X.path.steps.take N).length := lem
  rw [List.length_take] at lem
  have small : m ≤ N := by omega
  rw [up_to_cut _ small]
  obtain ⟨l₀, mem₀, z, sel, hit⟩ := h m small
  obtain ⟨l, res⟩ := reached_resolves mem₀
  refine reached_back res (R.crossed (a := X.path.upTo m) le qp lt has at_S run at_ (.inr ⟨X, mem, ⟨y, root⟩, m, rfl⟩) root
    res) (fun z hz => ?_) mem₀ during sel hit
  cases cov : z.covers d with
  | false => rfl
  | true => exact absurd (hz.under cov) untouched

/-- Once a row prefix has been accounted for, transport the resulting
node path through the earlier recorded turns. This uses the store at
offset zero and requires no successor of the running frame. -/
theorem RowPremises.node_path_before (R : RowPremises prog c r env ms p)
    {e t : Nat} {s : StrandId} {st : Strand P} {fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {w : Bool} {d : Place}
    (le : e ≤ t) (lt : t < p) (has : (ms e).hasFrame fr.act)
    (run : RunningFrame c env (ms t) s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (h : NodePath prog r (ms t) fr (ms t).store fn i b w d)
    (untouched : ¬ Touched ms e t 0 d) :
    NodePath prog r (ms t) fr (ms e).store fn i b w d := by
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, covers⟩ := h
  have prefixPath : anchorSteps X.path.steps <+: X.path.steps := List.takeWhile_prefix _
  refine ⟨bound, X, mem, ⟨y, root⟩, write, R.node_covers le (Nat.le_of_lt lt) lt has
    (.inl ⟨rfl, rfl⟩) run at_ mem root true (fun m small => ?_) untouched⟩
  have len : m ≤ (X.path.upTo (anchorSteps X.path.steps).length).steps.length := by
    change m ≤ (X.path.steps.take (anchorSteps X.path.steps).length).length
    rw [List.length_take, Nat.min_eq_left prefixPath.length_le]
    exact small
  have cut := covers_same (E := rootStore (ms t).store (ms t).store fr.act (X.path.upTo m))
    (fun z => (root_store_same (a := X.path.upTo m) root rfl z).symm) covers m len
  rw [up_to_cut _ small] at cut
  exact cut

/-- An activation cannot have begun another before its own first row. -/
private theorem running_since (R : RowPremises prog c r env ms p)
    {j first : Nat} {A B : ActId} {s : StrandId} {st : Strand P} {g : Frame P}
    (start : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (jp : j < p)
    (ready : FirstRuns c env ms j A first) (chain : BegunFrom c env ms p A B) :
    ∀ q ≤ p, ∀ s' st' fr, RunningFrame c env (ms q) s' st' fr → fr.act = B → first ≤ q := by
  induction chain with
  | self =>
    intro q qp s' st' fr run eq
    have after := begun_later R.run start jp .self qp (eq ▸ running_allocated run)
    exact Nat.le_of_not_lt fun lt => ready.first q s' st' fr after lt run eq
  | @step k z y h next _ begins lt ih =>
    intro q qp s' st' fr run eq
    have after := begun_later R.run begins lt .self qp (eq ▸ running_allocated run)
    exact Nat.le_trans (ih k (Nat.le_of_lt lt) z y h begins.running rfl) (Nat.le_of_lt after)

/-- Follow the actual chain of installations backwards. Each link reads
the child's entry from the machine immediately after installation, and
the parent's arguments from the node that performed that installation.
Only the preceding steps need to have been recorded. -/
theorem RowPremises.first_write_row (R : RowPremises prog c r env ms p)
    {j first t : Nat} {A : ActId} {s s' : StrandId} {st st' : Strand P} {g fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {d : Place}
    (start : BeginsAt c env (ms j) s st g (ms (j + 1)) A) (jp : j < p)
    (ready : FirstRuns c env ms j A first) (lt : t < p)
    (chain : BegunFrom c env ms p A fr.act) (passed : PassedTo c env r ms p A t d)
    (run : RunningFrame c env (ms t) s' st' fr) (node : AtNode prog r fr.point fn i f b)
    (path : NodePath prog r (ms t) fr (ms t).store fn i b true d) (clean : ¬ Touched ms first t 0 d) :
    RowCovers c env prog r ms t A (ms first).store true d := by
  have before (u v : Nat) (lo : first ≤ u) (hi : v ≤ t) : ¬ Touched ms u v 0 d := by
    rintro ⟨k, n, z, x, a, uk, earlier, made, writes, covers⟩
    refine clean ⟨k, n, z, x, a, Nat.le_trans lo uk, ?_, made, writes, covers⟩
    unfold Precedes at earlier ⊢
    omega
  have climb : ∀ B, BegunFrom c env ms p A B →
      ∀ q v, q ≤ v → v ≤ t → ∀ z y h, RunningFrame c env (ms q) z y h → h.act = B →
      ∀ name k gf gb, AtNode prog r h.point name k gf gb →
        EntryCover r (ms q) h name k gf (ms v).store true d →
          RowCovers c env prog r ms t A (ms first).store true d := by
    intro B above
    induction above with
    | self =>
      intro q v le hi z y h running eq name k gf gb site cover
      have lo := running_since R start jp ready .self q (by omega) z y h running eq
      have has : (ms first).hasFrame h.act := by rw [eq]; exact ready.has
      have result := R.entry_before lo le (by omega) hi running site has cover (before _ _ (Nat.le_refl _) hi)
      rw [eq] at result
      exact result
    | @step u s₀ st₀ g₀ next above begins up ih =>
      intro q v le hi z y h running eq name k gf gb site cover
      have uq : u < q := begun_later R.run begins up .self (by omega : q ≤ p) (eq ▸ running_allocated running)
      have lo := running_since R start jp ready above u (Nat.le_of_lt up) s₀ st₀ g₀ begins.running rfl
      have has : (ms (u + 1)).hasFrame h.act := by rw [eq]; exact begins.begun
      have row := R.entry_before (Nat.succ_le_of_lt uq) le (by omega) hi running site has cover
        (before _ _ (by omega) hi)
      rw [eq] at row
      obtain ⟨gn, l, parent, body, at_, _⟩ := beginner R.run R.laid R.paths begins up
      refine ih u (u + 1) (Nat.le_succ _) (by omega) s₀ st₀ g₀ begins.running rfl gn l parent body at_ ?_
      cases call : (body.node l).callSite? with
      | none => exact R.member_entry lt begins (by omega) at_ call row
      | some actual =>
        obtain ⟨X, mem, write, ⟨root, rooted⟩, cov⟩ :=
          R.call_over up (by omega : u < t) (Nat.le_of_lt lt) begins at_ call (passed.under above) row
        exact R.contributed_entry (g := g₀) (q := u) (e := u + 1) at_ (call_bound call) mem write rooted
          (covers_cut cov (anchorSteps X.path.steps).length)
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, cov⟩ := path
  refine climb fr.act chain t t (Nat.le_refl _) (Nat.le_refl _) s' st' fr run rfl fn i f b node ?_
  exact R.contributed_entry (g := fr) (q := t) (e := t) node bound mem write root
    (covers_same (fun z => (root_store_same (a := X.path) root rfl z).symm) cov)

/-- The concrete selection of a declared write at the first ready
frame. Its walk alone does not establish bounds or variant tags. -/
def EntrySelection (r : Realization T P) (m : Machine P) (g : Frame P)
    (fn : String) (i : Nat) (f : Fn T K) (d : Place) : Prop :=
  ∃ en ∈ f.boundary.row, en.cat = .writes ∧ ∃ ts k, EntryAt (r.states fn i) en ts k ∧
    ∃ x, rootSel m.store g.act (.refParam en.root) = some x ∧
      ∃ y, walkFrom (r.states fn i).tc (r.val m g) m.store (some x) (stepsDuringCall ts) = some y ∧
        ∃ z ∈ y.places, z.covers d = true

/-- Read a row cover at the activation's first node. The two nodes
may name offsets differently. Compare both with the same substitution
at installation, including an installation followed by cleanup. -/
theorem RowPremises.first_selection (R : RowPremises prog c r env ms p)
    {j first t : Nat} {s s₀ : StrandId} {st st₀ : Strand P} {g parent : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {d : Place}
    (start : BeginsAt c env (ms j) s₀ st₀ parent (ms (j + 1)) g.act) (after : j < first)
    (fp : first ≤ p) (tp : t ≤ p) (run : RunningFrame c env (ms first) s st g)
    (node : AtNode prog r g.point fn i f b)
    (row : RowCovers c env prog r ms t g.act (ms first).store true d) :
    EntrySelection r (ms first) g fn i f d := by
  obtain ⟨q, z, y, fr, name, l, gf, gb, qt, running, same, at_, en, mem, wr, cov⟩ := row
  have jp := Nat.lt_of_lt_of_le after fp
  have qp := Nat.le_trans qt tp
  have began : BeginsAt c env (ms j) s₀ st₀ parent (ms (j + 1)) fr.act := by rw [same]; exact start
  have later := begun_later R.run began jp .self qp (running_allocated running)
  obtain ⟨known, reachable⟩ := R.known qp running at_
  obtain ⟨initial, here⟩ := R.known fp run node
  rw [same] at known
  have named : name = fn := Began.same R.run start jp known qp initial fp
  subst name
  have declared := Option.some.inj (at_.fn.symm.trans node.fn)
  subst gf
  have defined := Option.some.inj (at_.body.symm.trans node.body)
  subst gb
  obtain ⟨ts, k, E⟩ := R.entry qp running at_ mem
  obtain ⟨us, k', U⟩ := R.entry fp run node mem
  obtain ⟨ts', eq, each⟩ := R.paths.own _ _ _ l _ _ en.root _ at_.fn at_.body reachable
    (row_cover mem) rfl E.whole
  obtain rfl : ts = ts' := congrArg RPlace.steps (Loc.path.inj eq)
  obtain ⟨us', res, shapes⟩ := each i here
  obtain rfl : us = us' := congrArg RPlace.steps (Loc.path.inj (Option.some.inj (U.whole.symm.trans res)))
  have sizes : k = k' := by
    have len := congrArg List.length (shapes : ts.map StepR.shape = us.map StepR.shape)
    rw [List.length_map, List.length_map, E.length, U.length] at len
    omega
  subst k'
  obtain ⟨x, root, _⟩ := entry_root E cov
  have offsets : SamePositions (r.val (ms q) fr) (r.val (ms first) g) ts us := by
    obtain ⟨gn, n, caller, body, site, reached⟩ := beginner R.run R.laid R.paths start jp
    cases call : (body.node n).callSite? with
    | none =>
      obtain rfl := Began.launched R.run initial start jp site call fp
      obtain rfl := Option.some.inj (site.fn.symm.trans node.fn)
      obtain rfl := Option.some.inj (site.body.symm.trans node.body)
      obtain ⟨bs, _, B⟩ := R.entry (Nat.le_of_lt jp) start.running site mem
      have left := (R.positions q qp z y fr _ l _ _ running at_).2.1 _ _ _ _ _ _ _ _ en.root ts bs
        began (R.run.reaches later qp) site call (row_cover mem) E.whole B.whole
      have right := (R.positions first fp s st g _ i _ _ run node).2.1 _ _ _ _ _ _ _ _ en.root us bs
        start (R.run.reaches after fp) site call (row_cover mem) U.whole B.whole
      exact Eq.trans left (Eq.symm right)
    | some actual =>
      obtain rfl := Began.callee R.run start jp site call fp initial
      obtain ⟨⟨ch, passed, stands⟩, back⟩ := R.passed (ms j) s₀ st₀ parent (ms (j + 1)) g.act gn n caller
        body actual f.boundary start (R.run.reaches jp (Nat.le_refl p)) site call (boundary_of node.fn)
      have atStart : rootSel (ms (j + 1)).store g.act (.refParam en.root) = some x :=
        (referent_congr (R.same_entry fp jp (running_has run) start.begun en.root)).trans root
      obtain ⟨paths, arg⟩ := back en.root x atStart
      obtain ⟨_, _, keep⟩ := stands en.root paths arg
      obtain ⟨loc, _, resolved, _⟩ := keep (.inl ⟨en, mem, rfl⟩)
      obtain ⟨dest, target⟩ := R.paths.called gn caller body n actual f b i paths (ch en.root) en _ loc
        site.fn site.body reached call node.fn node.body here mem arg (passed _ _ arg).1 U.whole resolved
      have compared : ComparedAs f.boundary actual.args ch (en.cat == .writes) ⟨.refParam en.root, en.steps⟩ _ :=
        .row en mem
      obtain ⟨base, bs, found, eq, _⟩ := R.paths.call gn caller body n actual f b i ch (en.cat == .writes)
        ⟨.refParam en.root, en.steps⟩ _ en.root us _ site.fn site.body reached call node.fn node.body here
        compared rfl (fun name paths h => (passed name paths h).1) U.whole target
      rw [eq] at target
      have passed' := passed
      rw [← same] at passed'
      have left := (R.positions q qp z y fr _ l _ _ running at_).1 _ _ _ _ _ gn n caller body actual ch
        (en.cat == .writes) ⟨.refParam en.root, en.steps⟩ _ en.root ts base bs began (R.run.reaches later qp)
        site call rfl passed' compared rfl E.whole found target
      have right := (R.positions first fp s st g _ i _ _ run node).1 _ _ _ _ _ gn n caller body actual ch
        (en.cat == .writes) ⟨.refParam en.root, en.steps⟩ _ en.root us base bs start (R.run.reaches after fp)
        site call rfl passed compared rfl U.whole found target
      exact Eq.trans left (Eq.symm right)
  have roots : x.RootsIn fun r => (ms first).store.root? r = (ms first).store.root? r :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have cover := covers_alike_at (vg := r.val (ms first) g) (tg := r.targets (ms first) g)
    (R.paths.cells _ _ _ _) root root roots shapes offsets E.plain E.cuts U.cuts cov
  obtain ⟨loc, listed, sel, selected, hit⟩ := cover en.steps.length (Nat.le_refl _)
  change loc ∈ (r.states fn i).reached true ⟨.refParam en.root, en.steps.take en.steps.length⟩ at listed
  rw [List.take_length, OverlapAt.reached, U.whole] at listed
  obtain rfl := List.mem_singleton.mp listed
  change walkFrom (r.states fn i).tc (r.val (ms first) g) (ms first).store
    (rootSel (ms first).store g.act (.refParam en.root)) (stepsDuringCall us) = some sel at selected
  rw [root] at selected
  exact ⟨en, mem, wr rfl, us, k, U, x, root, sel, selected, hit⟩

/-- Compare a storage only where a prefix selects it, including a
prefix of the known part of a saved target. The storage must also
cover the access being transported. -/
def AtCutStorage (prog : Prog T K) (r : Realization T P) (M : Machine P) (fr : Frame P) (S : Store)
    (fn : String) (i : Nat) (b : BodyView T) (d : Place) (check : Place → StepR T → Prop) : Prop :=
  ∀ X ∈ nodeContributes prog b i, (∃ y, X.path.root = .refParam y) →
    ∀ m ≤ (anchorSteps X.path.steps).length,
    ∀ l, (r.states fn i).resolve (X.path.upTo m) = some l →
    ∀ (pre : Loc T) (step : StepR T) tail,
      ((pre.extend [step]).extend tail = l ∨ (pre.extend [step]).extend tail = .path l.known) →
      ∀ q : Place, q.covers d = true →
      pre.select (r.states fn i).tc (r.val M fr) (rootStore M.store S fr.act (X.path.upTo m))
        fr.act (r.targets M fr) = some (.one q) →
      check q step

theorem RowPremises.node_reached_over (R : RowPremises prog c r env ms p)
    {M : Machine P} {S : Store} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) {w : Bool} {d : Place}
    (h : NodeReaches prog r M fr S fn i b w d)
    (stable : AtCutStorage prog r M fr S fn i b d
      (StorageAlike (r.states fn i).tc M.store S (fun z => z.covers d = false))) :
    NodePath prog r M fr M.store fn i b w d := by
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, reaches⟩ := h
  refine ⟨bound, X, mem, ⟨y, root⟩, write, ?_⟩
  intro m lem
  have lem : m ≤ (X.path.steps.take (anchorSteps X.path.steps).length).length := lem
  rw [List.length_take] at lem
  have small := Nat.le_trans lem (Nat.min_le_left _ _)
  rw [up_to_cut _ small]
  obtain ⟨z, hz, cov⟩ := reaches m small
  unfold Realization.reachedAt at hz
  obtain ⟨l, hl, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨sel, hsel, hz⟩ := ViewsProof.mem_places hz
  obtain ⟨l', res⟩ := reached_resolves hl
  have known : l'.known.root = .refParam y := (R.paths.rooted fn i (X.path.upTo m) l' res).trans root
  rw [(reached_root res hl).trans known] at hsel
  obtain ⟨plain, parts⟩ := R.parts fn f b i _ l' at_.fn at_.body (.inr ⟨X, mem, ⟨y, root⟩, m, rfl⟩) res
  let U := formationStore M.store S fr.act (.refParam y)
  let touched := fun q : Place => q.covers d = false
  have storage (pre : Loc T) (step : StepR T) (tail : List (StepR T)) (q : Place)
      (inside : (pre.extend [step]).extend tail = l' ∨ (pre.extend [step]).extend tail = .path l'.known)
      (atBase : pre.select (r.states fn i).tc (r.val M fr) U fr.act (r.targets M fr) = some (.one q)) :
      touched q ∨ StorageAlike (r.states fn i).tc M.store U touched q step := by
    cases eq : q.covers d with
    | false => exact .inl eq
    | true =>
      right
      by_cases entry : q.root = .binding fr.act (entryName y)
      · apply same_storage
        rw [entry]
        exact (Store.root?_setRoot_self _ _ _).symm
      have atRoot : U.root? q.root = S.root? q.root := Store.root?_setRoot_other _ _ entry
      have get := RowOperands.get_congr (p := q) atRoot
      have words (n : Nat) : wordAt U q n = wordAt S q n := by
        unfold wordAt
        rw [RowOperands.get_congr (p := q.below [n]) atRoot]
      have desc : descriptor U q = descriptor S q := by simp only [descriptor, words]
      have kept := stable X mem ⟨y, root⟩ m small l' res pre step tail inside q eq (by
        change pre.select _ _ (formationStore M.store S fr.act X.path.root) _ _ = _
        rw [root]
        exact atBase)
      refine ⟨fun t ht len head cap hd => kept.words t ht len head cap (desc.symm.trans hd),
        fun k t ps hp => kept.parts k t ps (get.symm.trans hp),
        fun t j v he hv => kept.segments t j v he (get.symm.trans hv)⟩
  have alike : LocAlike (r.states fn i).tc (r.val M fr) M.store U touched fr.act (r.targets M fr) l' := by
    obtain ⟨all, last⟩ := prefix_steps l'
    refine ⟨?_, ⟨fun h => plain (all _ h), fun s hs => parts s (last s hs),
      fun k step q atStep atBase => ?_⟩, ?_⟩
    · rw [known]
      exact referent_congr (Store.root?_setRoot_self S (.binding fr.act (entryName y))
        (M.store.root? (.binding fr.act (entryName y)))).symm
    · refine storage (.path ⟨l'.known.root, l'.known.steps.take k⟩) step
        (l'.known.steps.drop (k + 1)) q (.inr ?_) atBase
      show Loc.path ⟨l'.known.root, l'.known.steps.take k ++ [step] ++ l'.known.steps.drop (k + 1)⟩ = _
      rw [steps_split atStep]
    · rintro k t ss measured rfl
      refine ⟨fun h => plain (List.mem_append_right _ h), fun s hs => parts s (last_right hs),
        fun n step q atStep atBase => ?_⟩
      refine storage (.cover k t (ss.take n) measured) step (ss.drop (n + 1)) q (.inl ?_) atBase
      show Loc.cover k t (ss.take n ++ [step] ++ ss.drop (n + 1)) measured = _
      rw [steps_split atStep]
  exact reached_back res alike (fun _ hq => hq) hl false hsel ⟨z, hz, cov⟩

theorem RowPremises.node_reached_root (R : RowPremises prog c r env ms p)
    {M : Machine P} {S : Store} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (at_ : AtNode prog r fr.point fn i f b) {w : Bool} {d : Place}
    (h : NodeReaches prog r M fr S fn i b w d) (unchanged : S.root? d.root = M.store.root? d.root) :
    NodePath prog r M fr M.store fn i b w d := by
  apply R.node_reached_over at_ h
  intro X mem rooted m small l res pre step tail inside q above atBase
  exact same_storage step (by rw [← covers_root above, unchanged])

/-- A path that reaches the place of an access, read in a store since the frame
ran the node, covers it. -/
theorem RowPremises.node_reached (R : RowPremises prog c r env ms p) {e q t n : Nat} {S : Store} {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} (le : e ≤ t) (qp : q ≤ p)
    (lt : t < p) (has : (ms e).hasFrame fr.act) (at_S : StoreAt c env ms t n S) (run : RunningFrame c env (ms q) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) {w : Bool} {d : Place} (h : NodeReaches prog r (ms q) fr S fn i b w d)
    (untouched : ¬ Touched ms e t n d) : NodePath prog r (ms q) fr (ms e).store fn i b w d := by
  obtain ⟨bound, X, mem, ⟨y, root⟩, write, reaches⟩ := h
  refine ⟨bound, X, mem, ⟨y, root⟩, write, R.node_covers le qp lt has at_S run at_ mem root false (fun m lem => ?_) untouched⟩
  obtain ⟨z, hz, cov⟩ := reaches m lem
  unfold Realization.reachedAt at hz
  obtain ⟨l, hl, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨sel, hsel, hz⟩ := ViewsProof.mem_places hz
  obtain ⟨l', res⟩ := reached_resolves hl
  have same : l.root = X.path.root := (reached_root res hl).trans (R.paths.rooted fn i (X.path.upTo m) l' res)
  rw [same] at hsel
  exact ⟨l, hl, sel, hsel, z, hz, cov⟩

/-- A place that a frame's control wrote, or left to be written, and that the
frame's activation was passed lies under a path of the frame's node. -/
theorem RowPremises.node_written_at (R : RowPremises prog c r env ms p) {q t : Nat} (lt : q < p) (le : q ≤ t) {s : StrandId}
    {st : Strand P} {fr : Frame P} {ctl : Control P} (row : RowAt c env (ms q) s st fr ctl) {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b) {z : Place} (mem : z ∈ ctl.callWrites) {d : Place}
    (cov : (st.reached z).covers d = true) (passed : PassedTo c env r ms p fr.act t d) (w : Bool)
    {e : Nat} (eq : e ≤ q) (has : (ms e).hasFrame fr.act) (clean : ¬ Touched ms e q 0 d) :
    FullNode prog r (ms q) fr (ms e).store fn i b w d := by
  obtain ⟨run, store, evs, ran⟩ := row
  have qp := Nat.le_of_lt lt
  obtain ⟨hy, hh⟩ := running_mem run
  have root := covers_root cov
  rcases reached_or_copy (R.run.started qp) hy z with same | copy
  rotate_left
  · rw [← root] at copy
    exact (passed.1 copy).elim
  rw [same] at cov root
  obtain ⟨bound, X, contributed, write, ⟨y, rooted⟩, full, over⟩ := written_by_node R.laid.accepted R.laid.nodes
    (R.destinations q lt) R.written
    (R.stored q lt) run at_.site at_.fn at_.body ran mem
    (passed_in (passed.root root.symm) le hy hh .self at_.site (.inl rfl))
  refine ⟨bound, X, contributed, ⟨y, rooted⟩, fun _ => write, R.node_covers eq qp lt has
    (.inl ⟨rfl, rfl⟩) run at_ contributed rooted false (fun m lem => ?_) clean, ?_⟩
  · obtain ⟨x, hx, above⟩ := over m lem
    unfold Realization.placesAt OverlapAt.places at hx
    obtain ⟨sel, hsel, hx⟩ := ViewsProof.mem_places hx
    unfold OverlapAt.selected at hsel
    obtain ⟨l, res, hsel⟩ := Option.bind_eq_some_iff.mp hsel
    refine ⟨l, ?_, sel, (select_same (root_store_same rooted rfl) fr.act _ l).trans hsel, x,
      accessed_less (v := true) (fun _ => rfl) hx, ov_covers_trans above cov⟩
    unfold OverlapAt.reached
    rw [res]
    exact List.mem_cons_self
  · unfold Realization.placesAt OverlapAt.places at full
    obtain ⟨sel, hsel, hz⟩ := ViewsProof.mem_places full
    unfold OverlapAt.selected at hsel
    obtain ⟨l, res, hsel⟩ := Option.bind_eq_some_iff.mp hsel
    have named : NamedPath prog f b i X.path :=
      .inr ⟨X, contributed, ⟨y, rooted⟩, X.path.steps.length, by simp [CodePath.upTo]⟩
    have alike := R.crossed (n := 0) (S := (ms q).store) eq qp lt has (.inl ⟨rfl, rfl⟩)
      run at_ named rooted res
    have reached : l ∈ (r.states fn i).reached w X.path := by
      unfold OverlapAt.reached
      rw [res]
      exact List.mem_cons_self
    refine reached_back res alike (fun u hu => ?_) reached false
      ((select_same (root_store_same rooted rfl) fr.act _ l).trans hsel)
      ⟨z, accessed_less (v := true) (fun _ => rfl) hz, cov⟩
    cases hit : u.covers d with
    | false => rfl
    | true => exact absurd (hu.under hit) clean

theorem RowPremises.node_writes (R : RowPremises prog c r env ms p) {q t : Nat} (lt : q < p) (le : q ≤ t) {s : StrandId}
    {st : Strand P} {fr : Frame P} {ctl : Control P} (row : RowAt c env (ms q) s st fr ctl) {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b) {z : Place} (mem : z ∈ ctl.callWrites) {d : Place}
    (cov : (st.reached z).covers d = true) (passed : PassedTo c env r ms p fr.act t d) (w : Bool) :
    NodePath prog r (ms q) fr (ms q).store fn i b w d := by
  have clean : ¬ Touched ms q q 0 d := by
    rintro ⟨u, m, _, _, _, after, pre, _⟩
    unfold Precedes at pre
    omega
  obtain ⟨bound, X, contributed, root, write, cuts, _⟩ :=
    R.node_written_at lt le row at_ mem cov passed w (Nat.le_refl q) (running_has row.1) clean
  exact ⟨bound, X, contributed, root, write, cuts⟩

/-! ## The accesses of a frame's own step -/

/-- A place that a control names for the activation's own is none it was passed. -/
theorem CausePremises.own_place (R : CausePremises prog c r env ms p) {q t : Nat} (lt : q < p) (le : q ≤ t) {s₁ : StrandId}
    {st : Strand P} {fr : Frame P} {ctl : Control P} (row : RowAt c env (ms q) s₁ st fr ctl)
    (no : ¬ SuppliedRun r ms p fr.act) {z : Place} (mem : z ∈ ctl.ownPlaces)
    (passed : PassedTo c env r ms p fr.act t (st.reached z)) : False := by
  obtain ⟨run, store, evs, ran⟩ := row
  obtain ⟨hy, hh⟩ := running_mem run
  rcases at_row R.run R.laid R.paths (Nat.le_of_lt lt) run no with ⟨fn, i, f, b, at_, _⟩ | last
  · rcases (R.controls q lt s₁ st fr store evs ctl run ran z mem).2 fn i f b at_ with copy | out
    · exact passed.1 copy
    · exact out (passed_in passed le hy hh .self at_.site (.inl rfl))
  · obtain ⟨_, rfl⟩ := last _ _ _ ran
    cases mem

theorem CausePremises.own_earlier (R : CausePremises prog c r env ms p) {t : Nat} (lt : t < p) {A : ActId}
    (no : ¬ SuppliedRun r ms p A) {d : Place} (h : NamedAt Control.ownPlaces c env ms t A d)
    (passed : PassedTo c env r ms p A t d) : False := by
  obtain ⟨q, s₁, st, fr, ctl, less, _, row, rfl, z, mem, rfl⟩ := h
  exact R.own_place (Nat.lt_trans less lt) (Nat.le_of_lt less) row no mem passed

/-- An access of the step of a running frame at a node, at a place its activation
was passed, is at a destination of the activation's results, which the row
returns to, or lies under a path
of the node, read in the machine before the step. -/
theorem RowPremises.node_here (R : RowPremises prog c r env ms p) {t : Nat} (tp : t < p) {s₁ : StrandId} {y : Strand P} {fr : Frame P}
    (run : RunningFrame c env (ms t) s₁ y fr) (mine : stepBy c env (ms t) s₁ = some (ms (t + 1))) {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} (at_ : AtNode prog r fr.point fn i f b) {j : Nat} {s₀ : StrandId} {st₀ : Strand P}
    {g : Frame P} (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (function : FunctionAt c env ms p fr.act) :
    ∀ (n : Nat) (s : StrandId) (x : ActId) (a : Access), MadeAt ms t n s x a → PassedTo c env r ms p fr.act t a.place →
      (InResult (ms (j + 1)) fr.act a.place ∧ Leaves c env ms t n fr.act) ∨ NodePath prog r (ms t) fr (ms t).store fn i b a.writes a.place := by
  have le : t ≤ p := Nat.le_of_lt tp
  have reach := R.run.started le
  have step : stepAt c env (ms t) (.strand s₁) = some (ms (t + 1)) := mine
  have no := not_supplied R.run R.laid R.paths begins lt le run rfl at_
  obtain ⟨_, _, look, owes, mode, rest, frames⟩ := id run
  have hy : y ∈ (ms t).strands := List.mem_of_find?_eq_some look
  have hh : fr ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  have after : j < t := begun_later R.run begins lt .self le (running_allocated run)
  intro n
  induction n using Nat.strongRecOn with
  | _ n earlier =>
    intro s x a made passed
    obtain ⟨con, _, y', look', why⟩ := cause reach step made.listed
    obtain rfl : s₁ = s := con
    obtain rfl : y = y' := Option.some.inj (look.symm.trans look')
    have rowOf : ∀ {f : Frame P} {fs : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P},
        StepUses.Ran c (ms t) y f fs store evs ctl → fr = f ∧ RowAt c env (ms t) s₁ y fr ctl := fun ran => by
      obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans ran.frames)
      exact ⟨rfl, run, _, _, ran.row⟩
    cases why with
    | row ran stamped =>
      obtain ⟨physical, here, rfl⟩ := Option.map_eq_some_iff.mp stamped
      obtain ⟨rfl, _⟩ := rowOf ran
      obtain ⟨less, _⟩ := List.getElem?_eq_some_iff.mp here
      obtain ⟨now, hnow⟩ := prefix_store (point := fr.point) ran.row less
      have hnow : rowStoreBefore c (ms t) y fr n = some now := hnow
      have reaches := R.rows t tp s₁ y fr fn i f b _ _ _ n physical now run at_ ran.row here hnow
        (passed_in passed (Nat.le_refl t) hy hh .self at_.site (.inr ⟨n, hnow⟩)) passed.1 function
      by_cases touched : Touched ms t t n physical.place
      · obtain ⟨t', n', s', x', a', since, pre, made', writes, cov⟩ := touched
        have same : t' = t := by
          unfold Precedes at pre
          omega
        rw [same] at made' pre
        refine (earlier n' (by unfold Precedes at pre; omega) s' x' a' made' (passed.root (covers_root cov).symm)).imp ?_ ?_
        · exact fun ⟨⟨z, res, over⟩, left⟩ => ⟨⟨z, res, ov_covers_trans over cov⟩, left.later pre⟩
        · exact fun h => h.less (fun _ => writes) cov
      · exact .inr (R.node_reached (Nat.le_refl t) le tp (running_has run)
          (.inr ⟨s₁, y, fr, run, mine, (List.getElem?_eq_some_iff.mp made.listed).1, hnow⟩) run at_ reaches touched)
    | control ran made since =>
      obtain ⟨rfl, row⟩ := rowOf ran
      cases made with
      | named q mem adm =>
        rcases mem with mem | mem
        · exact .inr (R.node_writes tp (Nat.le_refl t) row at_ mem (ov_covers_refl _) passed _)
        · exact (R.causes.own_place tp (Nat.le_refl t) row no mem passed).elim
      | closed q mem adm => exact (R.causes.own_place tp (Nat.le_refl t) row no mem passed).elim
      | returned q mem vs ret adm =>
        cases ret
        exact .inl ⟨⟨_, (kept R.run t le y hy).dests fr hh q mem j s₀ st₀ g after begins, ov_covers_refl _⟩,
          .returned run mine ran.row (.inr ⟨rfl, since⟩)⟩
      | discarded vs ret => exact (passed.not_own rfl .self).elim
      | created kind walk v dest next is =>
        subst is
        rcases passed.2 with ⟨d, i, root, _⟩ | ⟨o, root, _, new⟩
        · cases kind <;> cases root
        · refine (new ⟨t, s₁, y, fr.act, Nat.le_refl t, mine, ?_, look, running_actor run, .self⟩).elim
          cases kind <;> cases root
          exact create_event reach mine look ran
    | late late =>
      cases late with
      | release owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
      | emptied owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
      | given owes' => exact absurd (owes'.symm.trans owes) (List.cons_ne_nil _ _)
      | copied _ _ _ _ mode' _ _ => cases mode'.symm.trans mode
      | reduced _ mode' => cases mode'.symm.trans mode
      | joined _ mode' => cases mode'.symm.trans mode
      | word _ mode' => cases mode'.symm.trans mode
      | test _ mode' => cases mode'.symm.trans mode
      | resumed _ mode' => cases mode'.symm.trans mode
      | produced mode' => cases mode'.symm.trans mode

/-! ## What `NodesCoverAccesses` claims -/

/-- What `NodesCoverAccesses` claims of place `d` of an access that strand `s'`
makes for `x` in the step after turn `t`. -/
def NodeClaim (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (ms : Nat → Machine P) (p t : Nat)
    (s' : StrandId) (x : ActId) (j : Nat) (A : ActId) (w : Bool) (d : Place) : Prop :=
  InResult (ms (j + 1)) A d ∨ (JoinReduces (ms t) s' d ∧ RunsFor c env prog r ms p A x) ∨
    ∃ q s₁ st fr home fn i f b, RunningFrame c env (ms q) s₁ st fr ∧ RunsFor c env prog r ms p A home ∧
      RunsWithin c env prog r ms p home fr.act ∧ AtNode prog r fr.point fn i f b ∧ Executing c env ms p fr.act q s₁ st fr t s' x ∧
      ∃ y ∈ nodeContributes prog b i, (∃ z, y.path.root = .refParam z) ∧ (w = true → y.write = true) ∧
        ∃ e, (e = q ∨ e = t ∧ x = fr.act ∧ ∃ st' o h seen next, (ms t).strand? s' = some st' ∧
            st'.mode = .atomic o h seen next) ∧
        (r.states fn i).CoversDuring (r.val (ms q) fr) (ms e).store home (r.targets (ms q) fr) w
          (y.path.upTo (anchorSteps y.path.steps).length) d

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem _root_.Kernel.RunsFor.trans {A B D : ActId} (above : RunsFor c env prog r ms p A B) (below : RunsFor c env prog r ms p B D) :
    RunsFor c env prog r ms p A D := by
  induction below with
  | self => exact above
  | member _ begins lt at_ node ih => exact .member ih begins lt at_ node

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem _root_.Kernel.RunsWithin.runsFor {A B : ActId} (h : RunsWithin c env prog r ms p A B) :
    RunsFor c env prog r ms p A B := by
  induction h with
  | self => exact .self
  | member _ begins lt at_ node ih => exact .member ih begins lt at_ (.inl node)

omit [TypeSys T] [ContractReads K] in
/-- A claim of a node of one that runs nodes for `A` is one for `A`. -/
theorem NodeClaim.up {t j j' : Nat} {s' : StrandId} {x A B : ActId} {w : Bool} {d : Place}
    (h : NodeClaim prog c r env ms p t s' x j B w d) (runs : RunsFor c env prog r ms p A B) :
    InResult (ms (j + 1)) B d ∨ NodeClaim prog c r env ms p t s' x j' A w d := by
  rcases h with res | ⟨red, below⟩ | ⟨q, s₁, st, fr, home, fn, i, f, b, run, below, rest⟩
  · exact .inl res
  · exact .inr (.inr (.inl ⟨red, runs.trans below⟩))
  · exact .inr (.inr (.inr ⟨q, s₁, st, fr, home, fn, i, f, b, run, runs.trans below, rest⟩))

end CallProof
end Kernel
