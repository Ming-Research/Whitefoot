module

public import Whitefoot.OwnProofs.StrandCount
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.WordsKept
public import Whitefoot.StateProof.Edges
public import Whitefoot.OwnProofs.ReturnPlaces

/-!
# What a row leaves to its control

A row of a running frame takes from the store the handles its control carries
(`row_moves`), and the places the control writes after it own nothing, so the
write loses no handle: a creation's, a further handle's or a joined result's
binding (`dest_quiet`), and the places a return writes (`return_dest_quiet`).
The rest reads from the realization of the step what the control needs: the
names a call binds are distinct, a return has one value for each result of
its function and of its type, a creation gives its state's walk, and the releases of
a scope exit meet the values their walks fit.
-/

@[expose] public section


namespace Kernel
namespace CountRows

open HandleCount HandleMoves StrandJoins ReturnPlaces Strands StrandCount Hold OpenStates

section Stores
variable {P : Type}

/-- Writes of a row keep the bindings within existing activations. -/
structure Kept (s t : Store) : Prop where
  unique : Unique t
  active : Active t
  acts : t.acts = s.acts

theorem Kept.write {s t u : Store} {hs : List ObjId} (h : Kept s t) {a : Access} {v : Option Held}
    (ha : a.defined t hs = true) (hp : t.put a.place v = some u) : Kept s u := by
  obtain ⟨w, rfl, _⟩ := put_root_value hp
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1
  refine ⟨unique_set h.unique _ _, h.active.set w ?_, by cases w <;> exact h.acts⟩
  intro act x hb
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1
  simpa [Store.rootExists, hb] using hn

theorem row_kept {r : StrandReach} {s : Store} (row : Row P) {t u : Store} {as es : List RowEvent}
    {ctl : Control P} (h : Kept s t) (he : execRow r row t as = .ok u es ctl) : Kept s u := by
  induction row generalizing t as with
  | finish c => cases he; exact h
  | outside => cases he
  | read p k ih =>
    simp only [execRow] at he
    split at he
    · exact ih _ h he
    · cases he
  | consume p k mark ih =>
    simp only [execRow] at he
    split at he
    · rename_i hd _ hp
      exact ih _ (h.write hd hp) he
    · cases he
  | write p v next ih =>
    simp only [execRow] at he
    split at he
    · rename_i hd hp
      exact ih (h.write hd hp) he
    · cases he
  | claim p update k ih =>
    simp only [execRow] at he
    split at he
    · rename_i hd _
      split at he
      · exact ih _ h he
      · split at he
        · rename_i hp
          exact ih _ (h.write hd hp) he
        · cases he
    · cases he

/-- Releasing a place leaves a value at each place it does not cover. -/
theorem holds_apart {s t : Store} {p q : Place} (put : s.put p none = some t) (off : p.covers q = false)
    (h : s.holds q = true) : t.holds q = true := by
  cases up : q.covers p with
  | false =>
    unfold Store.holds
    rw [StateProof.get?_put_apart put (by simp [Place.overlaps, off, up])]
    exact h
  | true =>
    obtain ⟨r, path⟩ := p
    obtain ⟨r', above⟩ := q
    obtain rfl : r = r' := ExitPlaces.covers_root up
    obtain ⟨rest, eq⟩ : above <+: path := ExitPlaces.covers_path up
    subst eq
    cases rest with
    | nil =>
      rw [List.append_nil, ExitPlaces.covers_self] at off
      cases off
    | cons i rest =>
      cases above with
      | nil =>
        obtain ⟨_, _, v', _, _, _, rfl⟩ := StateProof.put_part (i := i) (rest := rest) put
        simp [Store.holds, Store.get?, Store.root?_setRoot_self]
      | cons j above =>
        obtain ⟨_, v, v', _, _, set, rfl⟩ := StateProof.put_part (i := j) (rest := above ++ i :: rest) put
        obtain ⟨_, w, _, there, _⟩ := StateProof.setAt_above (j :: above) i rest v v' _ set
        simp [Store.holds, Store.get?, Store.root?_setRoot_self, there]

/-- The releases of a scope exit at bindings of the strand, each of whose
walks fits the value it meets, can be taken in their order. Each meets a value
where all hold one at the exit and none is of a place an earlier one covers.
The steps `rest` follow them where `Left`, which each release passes on, says
of the store they leave what those steps ask. -/
theorem ready_then {home : StrandId → StrandId} {full : Prop} {i : StrandId} {rest : List Pending}
    {Left : Store → List (Place × (Owned → List ObjId)) → Prop}
    (next : ∀ {s t : Store} {q : Place} {w : Owned → List ObjId} {rel : List (Place × (Owned → List ObjId))},
      Left s ((q, w) :: rel) → s.put q none = some t → Left t rel)
    (last : ∀ {s : Store}, Left s [] → StrandCount.Ready full home i s rest) :
    ∀ {rel : List (Place × (Owned → List ObjId))} {s : Store},
    (∀ pw ∈ rel, ∃ a x, pw.1.root = .binding a x ∧ home a.1 = i) →
    (full → (∀ pw ∈ rel, s.holds pw.1 = true) ∧ rel.Pairwise fun x y => x.1.covers y.1 = false) →
    (∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∀ v, (s.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles) →
    Left s rel → StrandCount.Ready full home i s ((rel.map fun (q, w) => Pending.release q w) ++ rest)
  | [], _, _, _, _, left => last left
  | (q, w) :: rel, s, roots, there, fits, left => by
    show StrandCount.Ready full home i s
      (.release q w :: ((rel.map fun (q, w) => Pending.release q w) ++ rest))
    obtain ⟨b, y, root, own⟩ := roots (q, w) List.mem_cons_self
    refine ⟨fun a x eq => ?_, fun away => absurd root (away b y)⟩
    obtain ⟨rfl, _⟩ := Root.binding.inj (root.symm.trans eq)
    refine ⟨own, fun edge => (there edge).1 (q, w) List.mem_cons_self, fits 0 q w rfl, fun h t _ put => ?_⟩
    refine ready_then next last (fun pw mem => roots pw (List.mem_cons_of_mem _ mem)) (fun edge => ?_)
      (fun k p u hk v hg => ?_) (next left put)
    · obtain ⟨held, order⟩ := there edge
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp order
      exact ⟨fun pw mem => holds_apart put (first pw mem) (held pw (List.mem_cons_of_mem _ mem)), rest⟩
    refine fits (k + 1) p u hk v ?_
    simpa [Store.releasedBefore, put] using hg

/-- Those of a scope exit, with nothing after them. -/
theorem ready_exit {home : StrandId → StrandId} {full : Prop} {i : StrandId} {rel : List (Place × (Owned → List ObjId))} {s : Store}
    (roots : ∀ pw ∈ rel, ∃ a x, pw.1.root = .binding a x ∧ home a.1 = i)
    (there : full → (∀ pw ∈ rel, s.holds pw.1 = true) ∧ rel.Pairwise fun x y => x.1.covers y.1 = false)
    (fits : ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∀ v, (s.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles) :
    StrandCount.Ready full home i s (rel.map fun (q, w) => Pending.release q w) := by
  have all := ready_then (rest := []) (Left := fun _ _ => True) (fun _ _ => trivial)
    (fun {s} _ => (trivial : StrandCount.Ready full home i s [])) roots there fits trivial
  rwa [List.append_nil] at all

/-- Those of a self-tail transfer, before the drop of the activation it
replaces: that activation owns nothing by then where each of its bindings that
owns something at the transfer is among the places released [FN-10]. -/
theorem ready_tail {home : StrandId → StrandId} {full : Prop} {i : StrandId} {b : ActId} (own : home b.1 = i)
    {rel : List (Place × (Owned → List ObjId))} {s : Store}
    (roots : ∀ pw ∈ rel, ∃ a x, pw.1.root = .binding a x ∧ home a.1 = i)
    (there : full → (∀ pw ∈ rel, s.holds pw.1 = true) ∧ rel.Pairwise fun x y => x.1.covers y.1 = false)
    (fits : ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∀ v, (s.releasedBefore rel k).get? q = some (.owned v) → (w v).Perm v.handles)
    (named : full → ∀ x v, s.root? (.binding b x) = some v → v.releaseWork = true →
      Place.binding b x ∈ rel.map (·.1)) :
    StrandCount.Ready full home i s ((rel.map fun (q, w) => Pending.release q w) ++ [.drop b]) := by
  refine ready_then (rest := [.drop b])
    (Left := fun s rel => full → ∀ x v, s.root? (.binding b x) = some v → v.releaseWork = true →
      Place.binding b x ∈ rel.map (·.1)) ?_ ?_ roots there fits named
  · intro s t q w rel left put edge x v root owns
    obtain ⟨ne, u, was, owned⟩ := RowOwners.owned_before put root owns
    rcases List.mem_cons.mp (left edge x u was owned) with eq | mem
    · exact absurd eq.symm ne
    · exact mem
  · intro s left
    refine ⟨own, fun edge x v root => ?_, trivial⟩
    cases owns : v.releaseWork with
    | false => rfl
    | true => exact absurd (left edge x v root owns) (by simp)

end Stores

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store}
  {evs : List RowEvent} {ctl : Control P}

/-- What the realization of a step says of its node and its control. -/
structure Judged (R : SeqRun C P Ty) (m : Machine P) (f : Frame P) (store : Store) (ctl : Control P)
    (fn j : Nat) (b : Body Ty) (node : Node Ty) (a : AState Ty) : Prop where
  point : R.nodeOf f.point = some (fn, j)
  body : R.prog[fn]? = some b
  atNode : b.nodes[j]? = some node
  state : R.stateAt fn j = some a
  control : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a node.evs
    store f.act ctl = true
  returns : retFits (ctxAt R.tc (R.pr fn) b j) ctl = true

theorem judged_at {fn j : Nat} (reach : R.Reached m) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) (point : R.nodeOf f.point = some (fn, j)) :
    ∃ b node a, Judged R m f store ctl fn j b node a := by
  have hz := realizes_at_node reach.1 running point
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, a, node, atNode, acts, leaves⟩ := stepRealizes_ok hz
  have control := (Bool.and_eq_true_iff.mp acts).2
  have returns := (stepLeaves_parts leaves).retFits
  obtain ⟨b, hb, hi, hj, rfl⟩ := nodeAt?_some atNode
  exact ⟨b, node, a, point, hb, hj, Realized.stateAt_of (R := R) hb hi, control, returns⟩

theorem judged (reach : R.Reached m) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) :
    ∃ fn j b node a, Judged R m f store ctl fn j b node a := by
  obtain ⟨fn, j, point, _⟩ := realizes_at reach.1 running
  exact ⟨fn, j, judged_at reach running res point⟩

/-- The names a call, a start or a self-tail transfer binds its arguments to
are distinct. -/
theorem argument_names (reach : R.Reached m) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl) {args : List (String × Held)}
    (is : (∃ entry dests n, ctl = .call entry args dests n) ∨ (∃ entry dest n w, ctl = .start entry args dest n w) ∨
      ∃ entry rel, ctl = .tail entry args rel) :
    (args.map Prod.fst).Nodup := by
  have names : ∀ k : Nat, ((R.prog[k]?).map Body.boundNames |>.getD []).Nodup := by
    intro k
    cases hb : R.prog[k]? with
    | none => simp
    | some b =>
      have formed : namesFormed R.prog = true := reach.1.2.2.2.2.2.2.2.2.1
      have h := List.all_eq_true.mp formed b (List.mem_of_getElem? hb)
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have outside : ctl.suppliedRow = false := by
    rcases is with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨fn, j, point, _⟩ := source_of_control reach.1 running res outside
  obtain ⟨b, node, a, J⟩ := judged_at reach running res point
  have hc := J.control
  rcases is with ⟨entry, dests, n, rfl⟩ | ⟨entry, dest, n, w, rfl⟩ | ⟨entry, rel, rfl⟩
  rotate_right
  · have same : args.map Prod.fst = b.boundNames := (controlMatches_tail hc).2.2.1
    have distinct := names fn
    rw [J.body] at distinct
    rw [same]
    exact distinct
  all_goals
    unfold controlMatches at hc
    generalize nodeReleases _ a node.evs = pair at hc
    obtain ⟨rels, ends⟩ := pair
  · have hk := (Bool.and_eq_true_iff.mp hc).2
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hk.1.1.2]
      exact names _
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hk.1.1.2]
      exact names _
    · contradiction
  · have hk := (Bool.and_eq_true_iff.mp hc).2
    split at hk
    · simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hk.1.1.2.1]
      exact names _
    · contradiction

/-- A return has one value for each result of its function, and at most one
where the function declares none. -/
theorem return_length {r : List Owned} {fn : Nat} {b : Body Ty} (reach : R.Reached m)
    (running : R.Running m s st f) (res : R.result m st f = .ok store evs (.ret r))
    (point : R.nodeOf.functionAt f.point = some fn) (body : R.prog[fn]? = some b) :
    r.length = b.results.length ∨ (b.results = [] ∧ r.length ≤ 1) := by
  rcases running_cases reach.1 running with ⟨fn', j, at_, _⟩ | library
  rotate_left
  · exact .inl (library.returns _ _ _ res fn b point body).1
  obtain ⟨b', node, a, J⟩ := judged_at reach running res at_
  simp only [NodeMap.functionAt, J.point] at point
  obtain rfl := Option.some.inj point
  obtain rfl := Option.some.inj (J.body.symm.trans body)
  have hc := J.control
  unfold controlMatches at hc
  generalize nodeReleases _ a node.evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i ss _ last
    have len : r.length = ss.length := beq_iff_eq.mp hk
    have typed := (callsTyped_at reach.1.2.2.2.1 J.body (List.mem_of_getElem? J.atNode) (Ev.mem_of_getLast? last)).1
    simp only [evTyped, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at typed
    rw [len]
    exact typed.elim .inr fun h => .inl h.1
  · contradiction

/-- Each value a return carries fits the result it is returned for. -/
theorem return_fits {r : List Owned} {fn : Nat} {b : Body Ty} (reach : R.Reached m)
    (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs (.ret r)) (point : R.nodeOf.functionAt f.point = some fn)
    (body : R.prog[fn]? = some b) : ∀ x ∈ r.zip b.results, fitsTy R.tc x.2 x.1 = true := by
  rcases running_cases reach.1 running with ⟨fn', j, at_, _⟩ | library
  rotate_left
  · exact (library.returns _ _ _ res fn b point body).2
  obtain ⟨b', node, a, J⟩ := judged_at reach running res at_
  simp only [NodeMap.functionAt, J.point] at point
  obtain rfl := Option.some.inj point
  obtain rfl := Option.some.inj (J.body.symm.trans body)
  exact fun x mem => List.all_eq_true.mp J.returns x mem

/-- The one value of a function with one result. -/
theorem return_one {r : List Owned} {fn : Nat} {b : Body Ty} {t : Ty} (reach : R.Reached m)
    (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs (.ret r)) (point : R.nodeOf.functionAt f.point = some fn)
    (body : R.prog[fn]? = some b) (result : b.results = [t]) : ∃ v, r = [v] ∧ fitsTy R.tc t v = true := by
  have len := return_length reach running res point body
  have fits := return_fits reach running res point body
  rw [result] at len fits
  match r, len, fits with
  | [v], _, fits => exact ⟨v, rfl, fits (v, t) (by simp)⟩
  | [], len, _ => simp at len
  | _ :: _ :: _, len, _ => simp at len

theorem quiet_count {t : Store} {d : Place} (h : Quiet t d) (o : ObjId) : heldCount o (t.get? d) = 0 := by
  cases hv : t.get? d with
  | none => rfl
  | some v =>
    show v.handleList.count o = 0
    rw [no_held_handles (h v hv)]
    rfl

theorem cells_lawful {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) : LawfulCells R.tc := by
  have all := reach.1
  unfold SeqRun.RealizesOn at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2

omit [DecidableEq Ty] in
/-- The creation type and the walk come from the same executing point.
For a supplied constructor, the value must fit the selected content type,
just as the operand of a source share must fit its declared type. -/
theorem creation_visits_of_fit {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {d : Place} {n : P} {ty : Ty} (law : LawfulCells R.tc) (walks : R.creationsWalkAt m)
    (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs (.create k w v d n))
    (mapped : R.nodeOf.creationType R.prog f.point k = some ty)
    (fit : fitsTy R.tc ty v = true) :
    Visits (w v) v ∧ ∀ u : Owned, u.handles = [] → w u = [] := by
  obtain ⟨actual, origin, walk⟩ := walks s st f store evs k w v d n running res
  have same : actual = ty := Option.some.inj (origin.symm.trans mapped)
  rw [walk, same]
  exact ⟨ReleaseWalks.releaseWalk_perm law fit, fun _ bare => ReleaseWalks.releaseWalk_bare bare⟩

/-- The places a row leaves to its control to write own nothing, where they
are bindings of the running activation. -/
theorem context_quiet (d : RowDone C P Ty) {q : Place} (hq : q ∈ d.ctl.pendingDest) {x : String}
    (root : q.root = .binding d.f.act x) : Quiet d.store q := by
  have live := rowOwnersLive C P Ty d
  unfold ownersLive at live
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp live).2 q hq
  intro v hv
  simpa [root, hv] using all

theorem dest_quiet (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) {q : Place}
    (hq : q ∈ ctl.pendingDest) {x : String} (root : q.root = .binding f.act x) : Quiet store q := by
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  obtain ⟨agrees, _⟩ := OpenStates.running_agrees run running stack
  obtain ⟨fn', j', b', a, point, body, state, agree⟩ := agrees
  rw [rf.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [rf.body] at body
  obtain rfl := Option.some.inj body
  have pass := (Joins.final_pass reach.1.1 reach.1.2.1 rf.body).choose_spec
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store, events := evs, ctl, reached := reach, running, point := rf.point, body := rf.body
      atNode := rf.hn, state
      out := SeqRun.outAt_of (R := R) rf.body (pass.atNode (List.getElem?_eq_some_iff.mp rf.hn).1).after, result := res
      agrees := agree, shared := SeqRun.shares_of_running run.share running rf.point rf.body state
      history := run }
  exact context_quiet d hq root

omit [Code C P] in
private theorem hole_quiet {lent : ObjId → Bool} {tc : TypeCells Ty} {val : Valuation} {t : Store} {trace : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    (h : frameAgrees lent tc val t trace rt b act holes releasing a = true)
    {p : Place} (hp : p ∈ holes) {x : String} (hx : p.root = .binding act x) : Quiet t p := by
  unfold frameAgrees at h
  simp only [Bool.and_eq_true] at h
  have ho := (Bool.and_eq_true_iff.mp h.1.1.2).2
  have he := List.all_eq_true.mp ho p hp
  intro v hv
  simpa [hx, hv] using he

private theorem waiting_quiet {R : SeqRun C P Ty} {m : Machine P} {frames : List (Frame P)} {p : Place}
    {act : ActId} {x : String} (hx : p.root = .binding act x) :
    ∀ {callers : List (Frame P)} {holes : List Place} {f : Frame P}, R.SuspendedAgree m frames holes f callers →
      p ∈ holes ++ f.dests → act ∈ callers.map Frame.act → Quiet m.store p
  | [], _, _, _, _, ha => by simp at ha
  | g :: rest, holes, f, hs, hp, ha => by
    rcases List.mem_cons.mp ha with he | hm
    · subst he
      obtain ⟨_, _, _, _, _, _, _, hg⟩ := hs.1
      exact hole_quiet hg hp hx
    · exact waiting_quiet hx hs.2.2.2 (List.mem_append_left _ hp) hm

/-- The place of a return in a binding is a waiting frame's or the entry's
caller's. -/
theorem return_act (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) {g : Frame P} {rest : List (Frame P)} (split : callers = g :: rest)
    {q : Place} (hq : q ∈ f.dests) {a : ActId} {x : String} (root : q.root = .binding a x) :
    a ∈ callers.map Frame.act ∨ CallerAct R a := by
  obtain ⟨_, waiting⟩ := running_agrees run running stack
  obtain ⟨_, _, t, _, _, _, ready⟩ :=
    pending_of_suspended callers [] f waiting [] f g rest (by rw [split]; rfl) q hq
  have typed := (Bool.and_eq_true_iff.mp ready).1
  unfold typedAt at typed
  rw [root] at typed
  have some_ : (R.rootTy (g :: rest) m.store (.binding a x)).isSome = true := by
    cases h : R.rootTy (g :: rest) m.store (.binding a x) with
    | none => simp [h] at typed
    | some _ => rfl
  rw [split]
  unfold SeqRun.rootTy at some_
  simp only [stackRootTy] at some_
  split at some_
  · rename_i k hk
    have act : k.act = a := by simpa using List.find?_some hk
    rw [← act]
    exact .inl (List.mem_map_of_mem (List.mem_of_find?_eq_some hk))
  · obtain ⟨_, typed⟩ := Option.isSome_iff_exists.mp some_
    exact .inr (StackOrder.callerAct_of_typed reach typed)

/-- After the row of a return the places it writes own nothing. -/
theorem return_dest_quiet (reach : R.Reached m) (run : R.AgreedRun m)
    (running : R.Running m s st f) (stack : st.frames = f :: callers) {g : Frame P}
    {rest : List (Frame P)} (split : callers = g :: rest)
    (res : R.result m st f = .ok store evs ctl) {q : Place} (hq : q ∈ f.dests)
    (root : (∃ a x, q.root = .binding a x) ∨ ∃ o, q.root = .state o) : Quiet store q := by
  rcases root with ⟨a, x, root⟩ | ⟨o, root⟩
  · rcases return_act reach run running stack split hq root with here | outer
    rotate_left
    · exact return_quiet reach run running stack res hq (.inr ⟨a, x, root, outer⟩)
    obtain ⟨agrees, waiting⟩ := running_agrees run running stack
    have after := suspendedFramesAgree C P Ty R m s st f callers store evs ctl reach running stack agrees waiting
      run res
    have quiet := waiting_quiet (R := R.valuedAt m) root after (List.mem_append_right _ hq) here
    rwa [Machine.afterRow_store] at quiet
  · exact return_quiet reach run running stack res hq (.inl ⟨o, root⟩)

/-- The counting argument shared by source and supplied rows. It uses
the actual store permutation and the roots protected by this execution. -/
theorem row_moves_of_roots {Θ : Says} {hist : Option (List (ObjId × ObjKind × Ty))}
    (unique : Unique m.store) (within : st.within = [])
    (keeps : R.RowsKeepHandlesAt m)
    (count : Count R (fun _ => 0) m hist) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl)
    (outside : ∀ (a : ActId) (x : String), R.order.home a.1 ≠ s → RootKept.Same (.binding a x) m.store store)
    (value : ∀ o, RootKept.Same (.frozen o) m.store store)
    (word : ∀ o, WordsKept.Kept o m.store store)
    (typed : Θ.holds m.store → Θ.holds store) :
    Moves R.order.home s st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m
      (m.afterRow s store evs) Θ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have perm := (keeps s st f store evs ctl running res).1
  have exec := res
  unfold Realized.result at exec
  have kept : Kept m.store store := row_kept _ ⟨unique, count.active, rfl⟩ exec
  have still : Moves R.order.home s st.holding [] [] [] (fun _ => 0) (fun _ => 0) m m := .still rfl rfl rfl rfl rfl
  have apart : ∀ o, o ∉ st.holding → RootKept.Same (.state o) m.store store := fun o ho =>
    RootKept.execRow_same _ _ exec _ fun c hc write eq => ho (ExitSeparate.writeHolding_mem within (by
      have adm := row_admitted exec c hc write
      simp only [Access.admitted, eq] at adm
      exact List.contains_iff_mem.mp adm))
  have base : Moves R.order.home s st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m
      ({ m with store := store } : Machine P) Θ := by
    refine .store rfl rfl rfl rfl (fun o => ?_) (fun _ => kept.unique) (fun _ => kept.active) (fun a ha => ?_)
      (fun a x v ne _ root => (outside a x ne).symm.trans root) (fun a x v ne _ _ root => Eq.trans (outside a x ne) root)
      (fun k o v root => ?_) (fun o away _ => fun ⟨k, there⟩ => ⟨k, ?_⟩) (fun r v root => ?_) (count.out mem still) typed
    · have eq := perm.count_eq o
      rw [List.count_append] at eq
      show (storeHandles m.store).count o + 0 = (storeHandles store).count o + ctl.carriedHandles.count o
      omega
    · have ha : a ∈ store.acts := ha
      rw [kept.acts] at ha
      exact .inl ha
    · cases k with
      | shared =>
        by_cases ho : o ∈ st.holding
        · exact .inr (.inl ⟨rfl, ho⟩)
        · exact .inl ((apart o ho).symm.trans root)
      | frozen => exact .inl ((value o).symm.trans root)
      | word =>
        rcases word o with same | ⟨was, z, now, bare⟩
        · exact .inl (Eq.trans (Eq.symm same) root)
        · refine .inr (.inr ⟨was, z, Option.some.inj (Eq.trans (Eq.symm root) now), fun w walk => ?_⟩)
          obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp walk
          have mem := List.mem_of_find?_eq_some found
          show (x.2 z).Perm z.handles
          rw [count.registry.bare x.1 x.2 mem z bare, bare]
    · cases k with
      | shared => exact (congrArg Option.isSome (apart o away)).trans there
      | frozen => exact (congrArg Option.isSome (value o)).trans there
      | word =>
        show (store.root? (.word o)).isSome = true
        rcases word o with same | ⟨_, z, now, _⟩
        · exact (congrArg Option.isSome same).trans there
        · rw [now]
          rfl
    · cases r with
      | binding a x => exact .inr (.inl ⟨a, x, rfl⟩)
      | state o => exact .inr (.inr ⟨.shared, o, rfl⟩)
      | constant c => exact .inl ((ConstantsKept.execRow_consts _ _ exec c).symm.trans root)
      | frozen o => exact .inr (.inr ⟨.frozen, o, rfl⟩)
      | word o => exact .inr (.inr ⟨.word, o, rfl⟩)
  exact ((base.trans (.emit _ _ _)).trans (.claims _ _)).weaken (fun _ h => h) (fun _ h => h) fun o => by simp

/-- Private rows that only write bindings of this strand can discharge
the root conditions from the actual access list, including consumes.
A claim on a word requires the separate word preservation argument. -/
theorem binding_moves {Θ : Says} {hist : Option (List (ObjId × ObjKind × Ty))}
    (unique : Unique m.store) (within : st.within = [])
    (keeps : R.RowsKeepHandlesAt m)
    (count : Count R (fun _ => 0) m hist) (running : R.Running m s st f)
    (res : R.result m st f = .ok store evs ctl)
    (writes : ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read →
      ∃ act x, a.place.root = .binding act x ∧ R.order.home act.1 = s)
    (typed : Θ.holds m.store → Θ.holds store) :
    Moves R.order.home s st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m
      (m.afterRow s store evs) Θ := by
  have exec := res
  unfold Realized.result at exec
  refine row_moves_of_roots unique within keeps count running res ?_ ?_ ?_ typed
  · intro act x other
    refine RootKept.execRow_same _ _ exec _ ?_
    intro a mem write eq
    obtain ⟨owner, _, atRoot, home⟩ := writes a mem write
    have same := (Root.binding.inj (atRoot.symm.trans eq)).1
    exact other (same ▸ home)
  · intro o
    refine RootKept.execRow_same _ _ exec _ ?_
    intro a mem write eq
    obtain ⟨_, _, atRoot, _⟩ := writes a mem write
    cases atRoot.symm.trans eq
  · intro o
    refine Or.inl (RootKept.execRow_same _ _ exec _ ?_)
    intro a mem write eq
    obtain ⟨_, _, atRoot, _⟩ := writes a mem write
    cases atRoot.symm.trans eq

/-- A row takes the handles its control carries from the store. -/
theorem row_moves {Θ : Says} {hist : Option (List (ObjId × ObjKind × Ty))} (reach : R.Reached m) (run : R.AgreedRun m)
    (keeps : R.RowsKeepHandlesAt m)
    (count : Count R (fun _ => 0) m hist) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl)
    (typed : Θ.holds m.store → Θ.holds store) :
    Moves R.order.home s st.holding [] [] [] (fun _ => 0) (fun o => ctl.carriedHandles.count o) m
      (m.afterRow s store evs) Θ := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have id : st.id = s := ExitOthers.strand_id running.2.2.1
  have fid : R.order.home f.act.1 = s :=
    (ExitHistory.frame_ids reach running.2.1 mem f (by rw [stack]; exact List.mem_cons_self)).trans id
  have within : st.within = [] := ((reached_strands reach.1 reach.2.2.1).2.2 st mem).within
  have wf := reach.2.2.1.wellFormed
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach running res
  have agrees := (running_agrees run running stack).1
  have exec := res
  unfold Realized.result at exec
  have outside : ∀ (a : ActId) (x : String), R.order.home a.1 ≠ s → RootKept.Same (.binding a x) m.store store :=
    fun a x ne =>
    RootKept.execRow_same _ _ exec _ fun c hc write eq =>
      ExitSeparate.exit_writes_apart (t := R.order.home a.1) (held := []) reach running res agrees fid within ne
        (fun _ _ h => nomatch h) c hc write (by
          rw [eq]
          show R.order.home a.1 = R.order.home a.1
          rfl)
  have value : ∀ o, RootKept.Same (.frozen o) m.store store := fun o =>
    BinderSet.row_keeps reach running res rf.point rf.body rf.hn (r := .frozen o) (fun _ => rfl) (fun _ eq => nomatch eq)
      (fun _ eq => nomatch eq) fun _ eq => nomatch eq
  have word : ∀ o, WordsKept.Kept o m.store store := WordsKept.row_words reach running res rf.point rf.body rf.hn
  exact row_moves_of_roots wf.2.1 within keeps count running res outside value word typed

end CountRows
end Kernel
