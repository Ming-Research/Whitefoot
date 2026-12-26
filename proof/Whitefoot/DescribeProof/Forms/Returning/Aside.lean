import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Eaten
import Whitefoot.DescribeProof.Forms.Holes
import Whitefoot.DescribeProof.Forms.MovedRead
import Whitefoot.DescribeProof.Forms.Moving
import Whitefoot.DescribeProof.Forms.Unreferred

/-!
# A binding only the acts have (part L8, #2124)

A propagation's acts put its outcome into a binding of their own, read the
payload there and let the binding leave. The row keeps no such binding, so its
records say nothing of these acts. They end no reference where none selects a
place of the binding (`Spares`): the binding's coming to exist
(`declare_aside`) and its leaving (`leave_aside`) then leave the arrival the
references the row's trace has. `outcome_read` is the way to the payload.
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing DescribeProof.Formed

section Spared

variable {σ : StateSetting}

/-- Each root of the state that holds a reference stands in the binding of its
name, and the reference selects no place of the binding `x` and has no support
there. -/
def Spares (st : State σ) (act : ActId) (a : ArrivalAt σ) (x : String) : Prop :=
  ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held → held.targets.isNone = false →
    q.root = .binding act r.1 ∧ ∀ p, p ∈ held.targets.getD [] ∨ p ∈ held.support.places → p.root ≠ .binding act x

/-- Neither a write of a whole root nor its leaving scope ends a reference that
is apart from it. -/
theorem spared_ends {held : Held} {x : Root}
    (off : ∀ p, p ∈ held.targets.getD [] ∨ p ∈ held.support.places → p.root ≠ x) :
    held.endedBy (.write ⟨x, []⟩) = false ∧ held.endedBy (.scopeEnd [x]) = false := by
  have each : ∀ ev : InvEv Place Root, (∀ hit, ev ≠ .other hit) →
      (∀ p : Place, p.root ≠ x → invalidates machineRel ev p = false ∧ rangePathEnds ev p = false) →
      held.endedBy ev = false := by
    intro ev plain apart
    have one : (held.targets.getD []).any (invalidates machineRel ev) = false := List.any_eq_false.2 fun p mem => by
      rw [(apart p (off p (.inl mem))).1]
      exact Bool.false_ne_true
    have two : held.support.endedBy ev = false := by
      have all : held.support.places.any (rangePathEnds ev) = false := List.any_eq_false.2 fun p mem => by
        rw [(apart p (off p (.inr mem))).2]
        exact Bool.false_ne_true
      cases ev with
      | other hit => exact absurd rfl (plain hit)
      | write _ => exact all
      | consume _ => exact all
      | scopeEnd _ => exact all
    unfold Held.endedBy
    rw [one, two]
    rfl
  refine ⟨each _ (fun _ h => by cases h) fun p ne => write_apart (Ne.symm ne),
    each _ (fun _ h => by cases h) fun p ne => ?_⟩
  have off : (p.root == x) = false := beq_eq_false_iff_ne.2 ne
  constructor
  · show ([x].any fun r => p.root == r) = false
    rw [List.any_cons, List.any_nil, off]
    rfl
  · show ([x].any fun r => p.root == r) = false
    rw [List.any_cons, List.any_nil, off]
    rfl

/-- Where the trace records every reference the store holds, and none of its
references is to a place of the binding `x`, the arrival's spare it. -/
theorem spares_of {st : State σ} {a : ArrivalAt σ} {act : ActId} {x : String} {t : History}
    (placed : ∀ r ∈ st.roots, ∀ q, a.place r.1 = some q → ∀ held, a.store.get? q = some held →
      held.targets.isNone = false → q.root = .binding act r.1)
    (logged : ExitHistory.Logged a.store t) (un : Unreferred t (.binding act x)) : Spares st act a x := by
  intro r mem q at_ held got refers
  refine ⟨placed r mem q at_ held got refers, fun p inside => ?_⟩
  obtain ⟨ts, targets⟩ : ∃ ts, held.targets = some ts := by
    cases e : held.targets with
    | none => simp [e] at refers
    | some ts => exact ⟨ts, rfl⟩
  obtain ⟨i, _, last, _⟩ := logged _ _ _ (root_of_reference got refers) targets
  obtain ⟨e, there, kind⟩ := last_event last
  rw [targets] at inside
  exact un i e there _ _ _ kind p inside

/-- A binding comes to exist with an owned value, and the arrival after it may
have any history that counts the references of the state as the one before it
does. -/
theorem declare_aside {st : State σ} {a b : ArrivalAt σ} {y root x ver : String} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st [.declare y root x ver] a b prior out) {act : ActId} {w : Owned}
    (at_ : b.place root = some (Place.binding act root)) (spares : Spares st act a root)
    (value : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon x) = some (.owned w)) {h : σ.History}
    (same : ∀ r ∈ st.roots, σ.refValid h (.binding act r.1) = σ.refValid a.history (.binding act r.1)) :
    ActsTaken σ st [.declare y root x ver] a { b with history := h } prior
      (FromAct st (.declare y root x ver) a { b with history := h } prior) := by
  cases taken with
  | cons _ _ _ _ _ _ _ _ here done_ =>
    cases done_
    refine taken_one fun v holds covers => ?_
    obtain ⟨batch, fresh, p, place, put, entry, took, others, constants, placement, typed, _⟩ := here v holds covers
    rw [at_] at place
    cases place
    refine ⟨batch, fresh, _, at_, put, entry, took, others, constants, placement, typed, ?_⟩
    have content := value v holds covers
    rw [← evalAll_supply v st batch fresh] at content
    unfold historyAfter
    rw [content, Bool.and_eq_true]
    refine ⟨?_, rfl⟩
    simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro r mem q at'
    refine .inr fun held got => ?_
    cases refers : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      obtain ⟨own, off⟩ := spares r mem q at' held got refers
      have ended : held.endedBy (.write (Place.binding act root)) = false := (spared_ends off).1
      refine .inr ?_
      show σ.refValid h q.root = (σ.refValid a.history q.root && !held.endedBy (.write (Place.binding act root)))
      rw [ended, own, same r mem, Bool.not_false, Bool.and_true]

/-- After such a binding its references spare it still. -/
theorem spares_declared {st : State σ} {a b : ArrivalAt σ} {act : ActId} {y root x ver : String} {w : Owned}
    (at_ : a.place root = some (Place.binding act root)) (spares : Spares st act a root)
    (store : b.store = a.store.setRoot (.binding act root) (some (.owned w))) (place : b.place = a.place) :
    Spares (st.perform (.declare y root x ver)) act b root := by
  intro r mem q at' held got refers
  rw [place] at at'
  have ne : q.root ≠ .binding act root := by
    intro same
    have whole := root_of_reference got refers
    rw [same, store, Store.root?_setRoot_self] at whole
    cases whole
    simp [Held.targets] at refers
  rw [store, Store.get?_setRoot_other _ _ ne] at got
  rcases declare_roots st y root x ver r mem with new | old
  · rw [new, at_] at at'
    cases at'
    exact absurd rfl ne
  · exact spares r old q at' held got refers

/-- The binding leaves, and the arrival stays as it is. -/
theorem leave_aside {st : State σ} {a : ArrivalAt σ} {act : ActId} {root : String}
    (at_ : a.place root = some (Place.binding act root)) (spares : Spares st act a root)
    (prior : SValuation → Prop) :
    ActsTaken σ st [.leave root] a a prior (FromAct st (.leave root) a a prior) := by
  refine taken_here fun v _ _ => ⟨rfl, fun n mem gone => ?_, ?_⟩
  · have known : st.has n.name = true := has_of_mem (show n ∈ st.nodes from mem)
    rw [known] at gone
    cases gone
  · have leaving : a.leaving root = [.binding act root] := by
      unfold ArrivalAt.leaving
      rw [at_]
      rfl
    unfold historyLeft
    rw [leaving]
    simp only [validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    intro r mem q at'
    refine .inr fun held got => ?_
    cases refers : held.targets.isNone with
    | true => exact .inl rfl
    | false =>
      obtain ⟨_, off⟩ := spares r mem q at' held got refers
      refine .inr ?_
      show σ.refValid a.history q.root =
        (σ.refValid a.history q.root && !held.endedBy (.scopeEnd [.binding act root]))
      rw [(spared_ends off).2, Bool.not_false, Bool.and_true]

/-- An arrival with the history of the row's trace has the references the
trace has, whatever the state is. -/
theorem valid_of_trace {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {m : Machine SourcePt}
    {s : StrandId} {acc : List RowEvent} {a : ArrivalAt σ}
    (is : a.history = hist (m.emit s (acc.map RowEvent.toEvKind)).trace) (act : ActId) (st : State σ) :
    ValidAs m s act acc st a ∧ EntriesValidAs m s act acc st a :=
  ⟨fun r _ => by rw [is]; exact (reads _ _).1, fun r _ => by rw [is]; exact (reads _ _).1⟩

/-! ## The payload -/

/-- The state after a declaration has its root, of the function's own, at the
version the declaration names, with the value's type. -/
theorem declared_root {st : State σ} {y root x ver : String} {ty : σ.Ty} (typed : st.tyOf (st.canon x) = some ty)
    (new : st.has ver = false) :
    (st.perform (.declare y root x ver)).formal? root = none ∧
      (st.perform (.declare y root x ver)).rootVer root = some ver ∧
        (st.perform (.declare y root x ver)).tyOf ver = some ty := by
  have eq : st.perform (.declare y root x ver) =
      { (st.addNode ver (.ver (.value (st.canon x))) ty).setRoot root ver with names := (y, root) :: st.names } :=
    declare_eq st y root x ver typed
  rw [eq]
  refine ⟨?_, setRoot_rootVer_self _ _ _, ?_⟩
  · rw [formal?_eq]
    exact ite_eq_left (by simp)
  · show ((st.addNode ver (.ver (.value (st.canon x))) ty).node? ver).map (·.ty) = some ty
    rw [addNode_node?_self _ _ _ _ new]
    rfl

/-- A payload's place in a binding that holds a value of its variant. -/
theorem payload_place {st : State σ} {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {root ver variant field : String} {act : ActId} {heap : Bool} {tag i : Nat} {parts : Parts} {ty el : σ.Ty}
    {names : List String} {y : Owned} (plain : st.formal? root = none) (now : st.rootVer root = some ver)
    (typed : st.tyOf ver = some ty) (at_ : a.place root = some (Place.binding act root))
    (got : a.store.get? (Place.binding act root) = some (.owned (.agg heap tag parts)))
    (variants : σ.variants ty = some names) (index : indexIn variant names = some tag)
    (payload : σ.payloadField ty variant field = some (i, el)) (part : parts.get? i = some (some y)) :
    placeUnder σ st v root [.payload variant field] = some ⟨.binding act root, [i]⟩ := by
  obtain ⟨_, places, _, roots, _⟩ := covers
  obtain ⟨p, here, agrees⟩ := roots (root, ver) (StateProof.mem_of_lookup _ now)
  dsimp only at here agrees
  unfold RootAgreement at agrees
  rw [plain] at agrees
  rw [at_] at here
  cases here
  have content : contentIn (evalAll σ v st) ver = some (.owned (.agg heap tag parts)) := agrees.1.symm.trans got
  have projection : st.projectionOf root = none := by
    unfold State.projectionOf
    rw [plain]
    rfl
  have here' : v.place root = some (Place.binding act root) := by rw [places]; exact at_
  have inner : (Owned.agg heap tag parts).at? [i] = some y := by simp [Owned.at?, part]
  have walk : walkPath σ (intIn (evalAll σ v st)) (.agg heap tag parts) ty [.payload variant field] = some ([i], el) := by
    simp [walkPath, variants, payload, index, Owned.tag?, inner]
  have inside : (Owned.agg heap tag parts).partAt [i] = true := by simp [Owned.partAt, Owned.at?]
  have same : SPath.canonical [.payload variant field] st.canon = [.payload variant field] := rfl
  have steps : ([.payload variant field] : SPath).isEmpty = false := rfl
  rw [placeUnder_eq, here', now]
  refine Eq.trans (b := some ⟨(Place.binding act root).root, (Place.binding act root).path ++ [i]⟩) ?_ rfl
  simp only [projection, same, steps, content, typed, walk, inside, Bool.false_eq_true, ↓reduceIte, Option.bind_some]

end Spared

section Outcome

variable {R : Reader} {src : SourceProgram} {env : Env} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent}

/-- **The payload of a value's variant, read in a binding only the acts have.**
The acts enter the arm of the value's variant, put the value into the binding
`o` and read the payload there. The arrival's store then holds the value at
`o`, where the row's has nothing, its places are those before the acts, and it
has the history of the row's trace. -/
theorem outcome_read (row : AtReads R src env m prior s f st0 strand fn stmt rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver pay variant field : String}
    {pats : List ArmPattern} {k tag i : Nat} {heap : Bool} {parts : Parts} {names : List String} {y : Owned}
    {ty el : (R.setting src).Ty}
    (edge : OnEdge R src f st0
      (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]]))
    (along : Along R src m prior s f st0 inputs done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (payload : (R.setting src).payloadField ty variant field = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, Along R src m prior s f st0 inputs
        (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]]))
        f.readAct b o ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll
          (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll
            (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]])))
          ((st0.applyAll
            (done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]])).canon pay) =
          some (.owned y) := by
  have lists : done ++ [.arm v pats k site, .declare o o v ver, .read pay o [.payload variant field]] =
      done ++ [.arm v pats k site] ++ [.declare o o v ver] ++ [.read pay o [.payload variant field]] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [lists] at edge ⊢
  -- The states on the way are well formed, and their acts are.
  have formed : ∀ xs ys, xs ++ ys = done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
      [.read pay o [.payload variant field]] → st0.actsFormed xs = true := by
    intro xs ys eq
    obtain ⟨after, there⟩ := edge
    rw [← eq, List.append_assoc] at there
    exact row.formed xs _ there
  have one : ∀ xs act, st0.actsFormed (xs ++ [act]) = true →
      (st0.applyAll xs).WellFormed = true ∧ act.formedIn (st0.applyAll xs) = true ∧
        (st0.applyAll xs).actsFormed [act] = true := by
    intro xs act all
    rw [actsFormed_append, Bool.and_eq_true] at all
    refine ⟨acts_wellFormed row.laws row.wellFormed all.1, ?_, all.2⟩
    simpa only [State.actsFormed, Bool.and_true] using all.2
  have perform : ∀ xs act, st0.applyAll (xs ++ [act]) = (st0.applyAll xs).perform act := fun xs act => by
    rw [State.applyAll_append]
    rfl
  obtain ⟨wf0, armed, arming⟩ := one done (.arm v pats k site)
    (formed _ ([.declare o o v ver] ++ [.read pay o [.payload variant field]]) (by simp only [List.append_assoc]))
  obtain ⟨_, declares, _⟩ := one (done ++ [.arm v pats k site]) (.declare o o v ver)
    (formed _ [.read pay o [.payload variant field]] rfl)
  obtain ⟨wf2, reads, _⟩ := one (done ++ [.arm v pats k site] ++ [.declare o o v ver])
    (.read pay o [.payload variant field]) (formed _ [] (List.append_nil _))
  -- The arm of the value's variant.
  have isVal : (st0.applyAll done).isVal ((st0.applyAll done).canon v) = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at armed
    exact armed.1
  have taken1 := taken_arm (site := site) wf0 pattern isVal typed variants index (a := a) (prior := held)
    fun w holds covers => ⟨heap, parts, value w holds covers⟩
  have along1 := along.step taken1
  obtain ⟨facts, shape⟩ := (arm_addsFacts (st0.applyAll done) v pats k site).shape
  have roots1 : (st0.applyAll (done ++ [.arm v pats k site])).roots = (st0.applyAll done).roots := by
    rw [perform]
    show ((st0.applyAll done).arm v pats k site).roots = _
    rw [shape]
  have value1 : ∀ w, FromAct (st0.applyAll done) (.arm v pats k site) a a held w →
      CoversUnder (R.setting src) (st0.applyAll (done ++ [.arm v pats k site])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.arm v pats k site])))
          ((st0.applyAll (done ++ [.arm v pats k site])).canon v) = some (.owned (.agg heap tag parts)) := by
    rw [State.applyAll_append]
    exact rootless_kept row.laws taken1 wf0 arming (rootless_one rfl) value
  have typed1 : (st0.applyAll (done ++ [.arm v pats k site])).tyOf
      ((st0.applyAll (done ++ [.arm v pats k site])).canon v) = some ty := by
    rw [State.applyAll_append]
    exact type_kept row.laws wf0 arming (rootless_one rfl) typed
  have valid1 : ValidAs m s f.readAct acc (st0.applyAll (done ++ [.arm v pats k site])) a := fun r mem =>
    valid r (roots1 ▸ mem)
  have spares1 : Spares (st0.applyAll (done ++ [.arm v pats k site])) f.readAct a o := fun r mem =>
    spares r (roots1 ▸ mem)
  -- The binding comes to exist.
  obtain ⟨c, out, taken2, store, placed, _⟩ := row.writes.takes s f strand row.ready row.at_ (.declare o o v ver)
    (st0.applyAll (done ++ [.arm v pats k site])) a _ acc (along1.inRow valid1.validWith edge.before) trivial
    (Place.binding f.readAct o) (some (.owned (.agg heap tag parts)))
    (a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))))
    (fun w holds covers => ⟨at_, (value1 w holds covers).symm⟩) (fun no => absurd no Bool.false_ne_true) rfl
  have at' : c.place o = some (Place.binding f.readAct o) := by
    rw [placed]
    exact at_
  have taken2 := declare_aside (h := R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace) taken2 at' spares1
    value1 fun r mem => (history _ _).1.trans (valid1 r mem).symm
  obtain ⟨b, isB⟩ : ∃ b : ArrivalAt (R.setting src),
      b = { c with history := R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace } := ⟨_, rfl⟩
  rw [← isB] at taken2
  have store : b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) := by
    rw [isB]
    exact store
  have placed : b.place = a.place := by
    rw [isB]
    exact placed
  have along2 := along1.step taken2
  have spares2 : Spares (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])) f.readAct b o := by
    rw [perform]
    exact spares_declared at_ spares1 store placed
  -- The payload is read there.
  obtain ⟨plain, now, typed2⟩ : (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).formal? o = none ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).rootVer o = some ver ∧
        (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).tyOf ver = some ty := by
    rw [perform (done ++ [.arm v pats k site])]
    refine declared_root typed1 ?_
    simp only [Act.formedIn, Bool.and_eq_true] at declares
    exact (fresh_parts declares.1.1).1
  have whole : b.store.get? (Place.binding f.readAct o) = some (.owned (.agg heap tag parts)) := by
    rw [store]
    exact Store.root?_setRoot_self _ _ _
  have inner : (Owned.agg heap tag parts).at? [i] = some y := by simp [Owned.at?, part]
  have got : b.store.get? ⟨.binding f.readAct o, [i]⟩ = some (.owned y) := by
    rw [store]
    simp only [Store.get?, Store.root?_setRoot_self, inner, Option.map_some]
  have place := fun w (_ : FromAct (st0.applyAll (done ++ [.arm v pats k site])) (.declare o o v ver) a b
      (FromAct (st0.applyAll done) (.arm v pats k site) a a held) w)
      (covers : CoversUnder (R.setting src)
        (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])) b w) =>
    payload_place covers plain now typed2 (by rw [placed]; exact at_) whole variants index payload part
  have taken3 := taken_one (σ := R.setting src)
    (st := st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver]))
    (act := .read pay o [.payload variant field]) (a := b) (b := b)
    (prior := FromAct (st0.applyAll (done ++ [.arm v pats k site])) (.declare o o v ver) a b
      (FromAct (st0.applyAll done) (.arm v pats k site) a a held)) fun w holds covers =>
    ⟨[], fun _ _ => rfl, (read_taken row.laws wf2 reads covers plain (place w holds covers) got).1⟩
  refine ⟨b, _, along2.step taken3, placed, store, by rw [isB], ?_, fun w from_ _ => ?_⟩
  · intro r mem
    rw [perform, (Extend.perform_quietWF row.laws (Extend.wellFormed_iff.1 wf2) _ reads rfl).1.roots] at mem
    exact spares2 r mem
  · rw [perform]
    exact read_value row.laws wf2 reads plain place got from_

end Outcome

end FormsProof

end Kernel
