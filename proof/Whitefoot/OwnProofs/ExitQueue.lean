import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.DistinctReleases
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.LiveSelectors
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.RowCreate

/-!
# What a scope exit puts on the pending queue

The static classification is independent of the store left by any later
step. At the time a release reaches the head of the queue, the reference
history relates the remaining holders' concrete roots to these static ones.
-/

namespace Kernel.ExitHistory
open ExitFacts ReleaseOwners

variable {C P Ty : Type} {b : Body Ty} {a : AState Ty}

/-- A local release can affect neither a surviving holder nor any of its
possible local targets or key sets. A release below the root leaves the root
due. The binding is no reference variable of the frame's function. -/
def DueBinding [DecidableEq Ty] (R : Realized C P Ty) (f : Frame P)
    (p : Place) (tail : List Pending) : Prop :=
  ∃ x, p.root = .binding f.act x ∧
    (∀ y, x ≠ entryName y) ∧
    (p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root) ∧
    (∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ ∀ t, b.decl? x ≠ some (t, .ref)) ∧
    atFrame R f fun _ a =>
      x ∉ a.live ∧ ∀ h ∈ a.holders, h.invalid = none → h.name ≠ x ∧
        (∀ l ∈ h.targets, l.root ≠ .binding x) ∧ ∀ d ∈ h.dependencies, d.selector.root ≠ .binding x

/-- The pending work of one strand, with the remaining queue attached
to each entry. Other strands' work never enters this queue. -/
def DueHead [DecidableEq Ty] (R : Realized C P Ty) (s : StrandId) (fs : List (Frame P))
    (head : Pending) (tail : List Pending) : Prop :=
  match head with
  | .endOfLife _ receiver => lifeReceiver R fs receiver tail
  | .release p _ =>
    (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) ∨
    (∃ f callers, fs = f :: callers ∧ DueBinding R f p tail) ∨
    (∃ a : ActId, fs = [] ∧ a.1 = s ∧ p = discardedResultPlace a ∧ tail = [.drop a]) ∨
    replacedRelease R fs s p tail
  | .drop a => (fs = [] ∨ replaced fs a) ∧ a.1 = s ∧ tail = []

def Due [DecidableEq Ty] (R : Realized C P Ty) (s : StrandId) (fs : List (Frame P))
    (ps : List Pending) : Prop :=
  ∀ i head tail, ps.drop i = head :: tail → DueHead R s fs head tail

/-- A binding whose value a node may release: one of the body that owns no live
value after it, or a temporary of the node. -/
def Eligible (b : Body Ty) (a : AState Ty) (x : String) : Prop :=
  (b.isOwn x = true ∧ x ∉ a.live) ∨ ∃ k, ExitPlaces.TempName k x

private theorem Eligible.declared (names : ExitPlaces.SourceNames b) {x : String}
    (h : Eligible b a x) (hx : (b.decl? x).isSome = true) :
    b.isOwn x = true ∧ x ∉ a.live := by
  rcases h with own | ⟨_, temp⟩
  · exact own
  · exact False.elim (Bool.false_ne_true ((names x hx).symm.trans temp.reserved))

private theorem Eligible.apart (names : ExitPlaces.SourceNames b) {x : String}
    (h : Eligible b a x) : ∀ y, x ≠ entryName y := by
  apply apart_from_parameters
  rcases h with ⟨own, _⟩ | ⟨k, rfl | ⟨i, rfl⟩⟩
  · left
    apply names
    cases hx : b.decl? x <;> simp [Body.isOwn, hx] at own ⊢
  · exact .inr (.inl ⟨k, rfl⟩)
  · exact .inr (.inr ⟨k, i, rfl⟩)

variable [DecidableEq Ty]

private def Clean (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  ∀ pre e post, es = pre ++ e :: post →
    (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = []

private theorem Clean.tail {c : Ctx Ty} {e : Ev Ty} {es : List (Ev Ty)}
    (h : Clean c a (e :: es)) : Clean c (evStep c a e).1 es :=
  fun pre f post hf => h (e :: pre) f post (by rw [hf]; rfl)

private def after (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :=
  es.foldl (fun s e => (evStep c s e).1) a

private theorem live_before (c : Ctx Ty) (es : List (Ev Ty)) (ha : a.live.Nodup)
    (clean : Clean c a es) {x : String} (hx : x ∈ (after c a es).live)
    (miss : writesBinding es x = false) : x ∈ a.live := by
  induction es generalizing a with
  | nil => exact hx
  | cons e es ih =>
    obtain ⟨nd, step⟩ := Occupancy.live_after_event c a ha e (clean [] e es rfl)
    simp only [writesBinding, List.any_cons, Bool.or_eq_false_iff] at miss
    exact ((step x (ih nd clean.tail hx miss.2)).resolve_left (fun mem =>
      Bool.false_ne_true (miss.1.symm.trans (List.contains_iff_mem.mpr mem)))).1

/-- Every occurrence of a projected move kills its root. The whole writes
of this event and the following events cannot revive it before cleanup. -/
private theorem ordered (c : Ctx Ty) (k : Nat) (es : List (Ev Ty)) (ha : a.live.Nodup)
    (clean : Clean c a es) (reuse : releasesBeforeReuse c es = true) :
    Ordered (Eligible c.body (after c a es)) (nodeReleasesFrom c k a es).1 := by
  induction es generalizing k a with
  | nil => exact Ordered.empty
  | cons e es ih =>
    rw [releasesBeforeReuse, Bool.and_eq_true] at reuse
    obtain ⟨nd, step⟩ := Occupancy.live_after_event c a ha e (clean [] e es rfl)
    have here : Ordered (Eligible c.body (after c a (e :: es))) (evTempReleases c a k e) := by
      refine ordered_event c a k e ?_ (.inr ⟨k, .inl rfl⟩) (fun i => .inr ⟨k, .inr ⟨i, rfl⟩⟩)
      intro p member x root ne
      have noWrite := List.all_eq_true.mp reuse.1 _ member
      have empty := Bool.eq_false_iff.mpr ne
      simp only [empty, Bool.false_or, root, Option.any, Bool.not_eq_true', writesBinding,
        List.any_cons, Bool.or_eq_false_iff] at noWrite
      have own : c.body.isOwn x = true := by
        unfold ownRoot at root
        split at root <;> try contradiction
        split at root <;> try contradiction
        rename_i h
        cases root
        exact (Bool.and_eq_true_iff.mp h).1
      refine .inl ⟨own, fun live => ?_⟩
      have prior := live_before c es nd clean.tail live noWrite.2
      exact ((step x prior).resolve_left (fun mem =>
        Bool.false_ne_true (noWrite.1.symm.trans (List.contains_iff_mem.mpr mem)))).2 p member root
    have both := here.append (ih (k+1) nd clean.tail reuse.2)
    cases es with
    | cons f es => cases e <;> simp only [nodeReleasesFrom] <;> exact both
    | nil =>
      cases e <;> simp only [nodeReleasesFrom] <;> try exact both
      rename_i scopes
      apply ordered_edge
      intro x hx own
      refine .inl ⟨own, fun live => ?_⟩
      have miss := (List.mem_filter.mp live).2
      simp [hx] at miss

abbrev Releases := List (Place × (Owned → List ObjId))

def queued (rs : Releases) := rs.map fun (p, w) => Pending.release p w

private theorem queued_places (rs : Releases) : pendingPlaces (queued rs) = rs.map Prod.fst := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons r.1) ih

theorem queued_drop_places (rs : Releases) (a : ActId) :
    pendingPlaces (queued rs ++ [.drop a]) = rs.map Prod.fst := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons r.1) ih

variable [Code C P] {R : Realized C P Ty} {m : Machine P}

omit [Code C P] in
theorem edge_lt {fn j k : Nat} {node : Node Ty} (form : programFormed R.tc R.pr R.prog = true)
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (edge : k ∈ node.succ ∨ node.back = some k) : k < b.nodes.length := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
  simp only [programFormed, Bool.and_eq_true] at form
  have edges := List.all_eq_true.mp form.1.1.1.2 b (List.mem_of_getElem? hb)
  have h := List.all_eq_true.mp edges j (List.mem_range.mpr lt)
  simp only [hn, Bool.and_eq_true] at h
  rcases edge with mem | back
  · have le := List.all_eq_true.mp h.1.1 k mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at le
    exact le.2
  · have le : k ≤ j := by simpa [back] using h.1.2
    exact Nat.lt_of_le_of_lt le lt

private theorem disjoint {now : Prop} {fn j k : Nat} {node : Node Ty} {o : AState Ty} {x : String}
    {K : Machine P → Prop} (reach : R.ReachedOver now K m) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ho : (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? = some (some o))
    (edge : k ∈ node.succ ∨ node.back = some k)
    (ha : R.stateAt fn k = some a) (hx : Eligible b o x) :
    x ∉ a.live ∧ ∀ h ∈ a.holders, h.invalid = none → h.name ≠ x ∧
      (∀ l ∈ h.targets, l.root ≠ .binding x) ∧ ∀ d ∈ h.dependencies, d.selector.root ≠ .binding x := by
  obtain ⟨acc, form, _, typed, _, _, _, _, names, _⟩ := reach.1
  have source := ExitPlaces.sourceNames names (List.mem_of_getElem? hb)
  have ins := Realized.ins_of_stateAt hb ha
  have lt := edge_lt (R := R) form hb hn edge
  obtain ⟨_, pass⟩ := Joins.final_pass acc form hb
  have transfer := Joins.edge_transfer pass form hb hn edge (Option.bind_eq_some_iff.mpr ⟨_, ho, rfl⟩) ins
  obtain ⟨nd, atK⟩ : ∃ nd, b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem lt⟩
  have fk := Creation.formed_at form hb ins atK
  simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at fk
  have dead : x ∉ a.live := by
    intro live
    have own : b.isOwn x = true := fk.2 x live
    have decl : (b.decl? x).isSome = true := by
      cases h : b.decl? x <;> simp [Body.isOwn, h] at own ⊢
    exact (hx.declared source decl).2 ((transfer.live x).mpr live)
  refine ⟨dead, ?_⟩
  intro h hm hv
  constructor
  · intro eq
    have ref := FirstEvent.declared_at (pr := R.pr fn) names typed hb lt ins h hm
    rw [eq] at ref
    have decl : (b.decl? x).isSome = true := by
      cases he : b.decl? x <;> simp [Body.isRef, he] at ref ⊢
    have own := (hx.declared source decl).1
    have eq : some BindMode.ref = some BindMode.own :=
      (beq_iff_eq.mp ref).symm.trans (beq_iff_eq.mp own)
    contradiction
  · have nodes : LiveTargets.NodesFormed R.tc (R.pr fn) R.prog fn b := by
      intro i hi e he
      obtain ⟨n, hat⟩ : ∃ n, b.nodes[i]? = some n := ⟨_, List.getElem?_eq_getElem hi⟩
      rw [hat, Option.getD_some] at he
      have formed := Creation.formed_at form hb (pass.atNode hi).before hat
      have et := callsTyped_at typed hb (List.mem_of_getElem? hat) he
      simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at formed
      exact ⟨formed.1.2 e he, formed.1.1.1.1.1.2 e he, et.1⟩
    have live := (LiveTargets.pass_live pass form hb nodes k lt).1
    have keys := (LiveSelectors.pass_selectors_live pass form hb nodes k lt).1
    rw [Option.some.inj (Option.some.inj ((pass.atNode lt).before.symm.trans ins))] at live keys
    exact ⟨fun l hl eq => dead (live h hm hv l hl x eq), fun d hd eq => dead (keys h hm hv d hd x eq)⟩

private theorem drop_queued (i : Nat) (rs : Releases) :
    (queued rs).drop i = queued (rs.drop i) := by
  induction i generalizing rs with
  | zero => rfl
  | succ n ih => cases rs with
    | nil => rfl
    | cons r rs => exact ih rs

/-- A close owes at most the end of life of its handle's object, which
delivers to the close's binding or to nothing. -/
theorem close_owes {P : Type} {m n : Machine P} {s : StrandId} {qs : List Pending} {hs : List ObjId} {handle dest : Place}
    (he : Kernel.close m s hs handle dest = .ok (n, qs)) :
    qs = [] ∨ ∃ o r, qs = [.endOfLife o r] ∧ (r = none ∨ r = some dest) := by
  simp only [Kernel.close] at he
  split at he
  · simp only [endHandle] at he
    repeat' split at he
    all_goals first
      | (cases he; done)
      | (cases he; exact .inl rfl)
      | (cases he; exact .inr ⟨_, _, rfl, .inl rfl⟩)
      | (cases he; exact .inr ⟨_, _, rfl, .inr rfl⟩)
  · cases he
  · cases he

/-- What the row of a close says of its handle's place: it is the whole of an
owner the body declares, no binding of an atomic statement and no name of the
machine's. -/
theorem close_handle {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {handle dest : Place} {n : P} {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events (.close handle dest n)) :
    ∃ fn j b node x y t, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      node.evs.getLast? = some (.close x y) ∧ handle = Place.binding f.act y ∧ dest = Place.binding f.act x ∧
      b.decl? y = some (t, .own) ∧ y ∉ b.atomicBinders ∧ (∀ z, y ≠ entryName z) ∧
      ∀ i, y ≠ tempName "arg" i := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, atNode, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, _, hn, rfl⟩ := nodeAt?_some atNode
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨x, y, last, from_, place, _⟩ := controlMatches_close acts.2
  have typed := (callsTyped_at reach.1.2.2.2.1 hb (List.mem_of_getElem? hn) (Ev.mem_of_getLast? last)).1
  obtain ⟨t, decl⟩ : ∃ t, b.decl? y = some (t, .own) := by
    simp only [evTyped] at typed
    split at typed
    · rename_i th _ dy
      exact ⟨th, dy⟩
    · cases typed
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
  have source := ExitPlaces.sourceNames names (List.mem_of_getElem? hb) y (by rw [decl]; rfl)
  refine ⟨fn, j, b, node, x, y, t, point, hb, hn, last, from_, place, decl, ?_,
    apart_from_parameters (.inl source), ?_⟩
  · intro binder
    obtain ⟨_, ref⟩ := Guards.binder_ref reach.1.2.2.2.1 hb binder
    rw [decl] at ref
    cases ref
  · intro i eq
    rw [eq, WholeNames.machineName_tempName] at source
    cases source

omit [Code C P] in
private theorem close_binds (c : Ctx Ty) (s : AState Ty) (x y : String) :
    x ∈ (evStep c s (.close x y)).1.live := by
  simp only [evStep, AState.bind]
  split
  · rename_i h
    simpa using h
  · simp

/-- The binding of a close is a live owner where the closing frame goes on. -/
theorem close_receiver_at {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {handle dest : Place} {n : P} {on : Machine P → Prop}
    {over : Machine P → StepSource → Machine P → Prop}
    (real : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val) (here : on m)
    (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events (.close handle dest n)) :
    closeReceiver R { f with point := n } dest := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at real run (fun _ => here)
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, atNode, acts, _⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed real.2.1 atNode
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some atNode
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨x, y, last, _, place, next⟩ := controlMatches_close acts.2
  obtain ⟨k, point, edge⟩ := next.at_node (node := node) hn
  have mem : Ev.close x y ∈ node.evs := Ev.mem_of_getLast? last
  have typed := (callsTyped_at real.2.2.2.1 hb (List.mem_of_getElem? hn) mem).1
  obtain ⟨tx, t, decl, result⟩ : ∃ tx t, b.decl? x = some (tx, .own) ∧ closeResult R.tc tx t = true := by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th dx _
      simp only [Bool.and_eq_true, Option.any_eq_true] at typed
      obtain ⟨_, t, _, result⟩ := typed
      exact ⟨tx, t, dx, result⟩
    · cases typed
  refine ⟨x, tx, t, fn, k, b, place, point, hb, decl, result, ?_, ?_⟩
  · intro binder
    obtain ⟨_, ref⟩ := Guards.binder_ref real.2.2.2.1 hb binder
    rw [decl] at ref
    cases ref
  · intro a ha
    let ctx := ctxAt R.tc (R.pr fn) b j
    obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
    have recd := pass.atNode lt
    have eqi := Option.some.inj (Option.some.inj (recd.before.symm.trans hi))
    have output : (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? =
        some (some (after ctx input node.evs)) := by
      rw [recd.after]
      simp only [Joins.output, eqi, hn, Option.getD_some, Joins.passEvents_fst]
      rfl
    have edge' : k ∈ node.succ ∨ node.back = some k := by
      simpa only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] using edge
    have transfer := Joins.edge_transfer pass real.2.1 hb hn edge'
      (Option.bind_eq_some_iff.mpr ⟨_, output, rfl⟩) (Realized.ins_of_stateAt hb ha)
    refine (transfer.live x).mp ?_
    rcases Guards.split_last node.evs with none_ | ⟨pre, e, whole⟩
    · rw [none_] at last
      cases last
    · obtain rfl : e = .close x y := by
        rw [whole] at last
        simpa using last
      show x ∈ (after ctx input node.evs).live
      rw [whole]
      unfold after
      rw [List.foldl_append]
      exact close_binds _ _ x y

theorem close_receiver {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {handle dest : Place} {n : P} {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events (.close handle dest n)) :
    closeReceiver R { f with point := n } dest :=
  close_receiver_at (R := R) reach.1 (.inr ⟨trivial, rfl⟩) run res

/-- What a row says of the releases its scope exit or self-tail transfer
leaves: each is of a binding of its activation that is neither an entry copy nor
a reference variable of its function, owns no live value after the node, and
whose root a later one of them releases where it releases a part [STOR-3]. -/
theorem exit_names {st : Strand P} {f : Frame P} {store : Store} {s : StrandId}
    {events : List RowEvent} {ctl : Control P} {rs : Releases}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events ctl) (releases : ctl.exitReleases = some rs) :
    ∃ fn j b node input o, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? = some (some o) ∧
      controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) input node.evs store f.act ctl =
        true ∧
      (∀ i p w qs, rs.drop i = (p, w) :: qs → ∃ x, Eligible b o x ∧ p.root = .binding f.act x ∧
        (∀ y, x ≠ entryName y) ∧ (p.path ≠ [] → ∃ q ∈ qs.map Prod.fst, q.root = p.root) ∧
        ∀ t, b.decl? x ≠ some (t, .ref)) ∧
      R.stateAt fn j = some input ∧ o = after (ctxAt R.tc (R.pr fn) b j) input node.evs := by
  obtain ⟨fn, j, here, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, atNode, acts, _⟩ := stepRealizes_ok hz
  have clean := event_not_rejected reach.1.1 atNode
  have formed := nodeFormed_of_programFormed reach.1.2.1 atNode
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some atNode
  let ctx := ctxAt R.tc (R.pr fn) b j
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
  have recd := pass.atNode lt
  have eqi := Option.some.inj (Option.some.inj (recd.before.symm.trans hi))
  have nd := (pass.goodAt lt).1.liveNodup
  rw [eqi] at nd
  have output : (analyzeBody R.tc (R.pr fn) b).pass.outs[j]? =
      some (some (after ctx input node.evs)) := by
    rw [recd.after]
    simp only [Joins.output, eqi, hn, Option.getD_some, Joins.passEvents_fst]
    rfl
  simp only [nodeFormed, Bool.and_eq_true] at formed
  have reuse := formed.1.1.1.1.1.1.1.2
  have groups := ordered ctx 0 node.evs nd clean reuse
  simp only [stepActs, Bool.and_eq_true] at acts
  change Ordered (Eligible b (after ctx input node.evs)) (nodeReleases ctx input node.evs).1 at groups
  have matched := controlMatches_releases acts.2 releases
  obtain ⟨_, _, _, _, _, _, _, _, namesOK, _⟩ := reach.1
  have written := ExitPlaces.sourceNames namesOK (List.mem_of_getElem? hb)
  refine ⟨fn, j, b, node, input, after ctx input node.evs, here, hb, hn, output, acts.2,
    fun i p w qs rest => ?_, Realized.stateAt_of (R := R) hb hi, rfl⟩
  obtain ⟨x, eligible, root, whole⟩ :=
    groups.concrete matched i p (by rw [rest]; exact List.mem_cons_self)
  refine ⟨x, eligible, root, Eligible.apart written eligible, fun proper => ?_, fun t decl => ?_⟩
  · rw [rest, List.map_cons, List.mem_cons] at whole
    exact ⟨⟨p.root, []⟩, whole.resolve_left fun eq => proper (congrArg Place.path eq.symm), rfl⟩
  · have own : (b.decl? x).map (·.2) = some BindMode.own :=
      beq_iff_eq.mp (eligible.declared written (by rw [decl]; rfl)).1
    rw [decl] at own
    exact nomatch (Option.some.inj own : BindMode.ref = BindMode.own)

/-- Use the analysis of the actual edge even while the destination
cannot run because releases are due. -/
theorem scope_due {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {ends : List String} {rs : Releases} {n : P}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events (.scopeExit ends rs n)) (callers : List (Frame P)) :
    Due R st.id ({ f with point := n } :: callers) (queued rs) := by
  obtain ⟨fn, j, b, node, input, o, _, hb, hn, output, control, each, _⟩ := exit_names reach run res rfl
  unfold controlMatches at control
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) input node.evs = pair at control
  obtain ⟨rels, names⟩ := pair
  cases point : R.nodeOf n with
  | none => simp [point] at control
  | some pos =>
    obtain ⟨g, k⟩ := pos
    simp only [point, ctxAt, hn, Option.map_some, Option.getD_some, Bool.and_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at control
    obtain ⟨_, rfl, edge⟩ := control
    intro i head tail hd
    rw [drop_queued] at hd
    cases rest : rs.drop i with
    | nil => rw [rest] at hd; contradiction
    | cons pair qs =>
      obtain ⟨p, w⟩ := pair
      rw [rest] at hd
      cases hd
      obtain ⟨x, eligible, root, entry, part, own⟩ := each i p w qs rest
      refine Or.inr (Or.inl ⟨_, _, rfl, x, root, entry, ?_, ⟨_, _, _, point, hb, own⟩, ?_⟩)
      · intro proper
        change ∃ q ∈ pendingPlaces (queued qs), q.root = p.root
        rw [queued_places]
        exact part proper
      · intro fn' k' b' a pt body state
        change R.nodeOf n = _ at pt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans point))
        obtain rfl := Option.some.inj (body.symm.trans hb)
        exact disjoint reach hb hn output edge state eligible

/-- A binding whose release a scope exit queues, where the body declares it, is
an own-mode one that the analysis holds dead after the node's events. -/
theorem scope_dead {s : StrandId} {st : Strand P} {f : Frame P} {store : Store}
    {events : List RowEvent} {ends : List String} {rs : Releases} {n : P}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok store events (.scopeExit ends rs n)) {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node) (state : R.stateAt fn j = some a) :
    ∀ pw ∈ rs, ∃ x, pw.1.root = .binding f.act x ∧ ((b.decl? x).isSome = true →
      b.isOwn x = true ∧
        x ∉ (node.evs.foldl (fun s e => (evStep (ctxAt R.tc (R.pr fn) b j) s e).1) a).live) := by
  obtain ⟨fn', j', b', node', input, o, here, hb, hn, _, _, each, there, left⟩ := exit_names reach run res rfl
  obtain ⟨efn, ej⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans point))
  subst efn
  subst ej
  obtain rfl := Option.some.inj (hb.symm.trans body)
  obtain rfl := Option.some.inj (hn.symm.trans atNode)
  obtain rfl := Option.some.inj (there.symm.trans state)
  subst left
  obtain ⟨_, _, _, _, _, _, _, _, namesOK, _⟩ := reach.1
  have written := ExitPlaces.sourceNames namesOK (List.mem_of_getElem? hb)
  intro pw mem
  obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
  obtain ⟨x, eligible, root, _⟩ :=
    each i pw.1 pw.2 (rs.drop (i + 1)) (by rw [List.drop_eq_getElem_cons lt, eq])
  exact ⟨x, root, eligible.declared written⟩

end Kernel.ExitHistory
