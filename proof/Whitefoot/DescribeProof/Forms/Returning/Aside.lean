module

public import Whitefoot.DescribeProof.Transfers
public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Eaten
public import Whitefoot.DescribeProof.Forms.Holes
public import Whitefoot.DescribeProof.Forms.MovedRead
public import Whitefoot.DescribeProof.Forms.Moving
public import Whitefoot.DescribeProof.Forms.Unreferred
public import Whitefoot.StateProof.ExitView

/-!
# A binding only the acts have (part L8, #2124)

A propagation's acts put its outcome into a binding of their own, read the
payload there and let the binding leave. The row keeps no such binding, so its
records say nothing of these acts. They end no reference where none selects a
place of the binding (`Spares`): the binding's coming to exist
(`declare_aside`) and its leaving (`leave_aside`) then leave the arrival the
references the row's trace has. `outcome_read` is the way to the payload.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs DescribeProof.Formed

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

/-- A temporary holding an owned value changes no reference when all
its possible targets and support places are elsewhere. -/
theorem Spares.history {st : State σ} {a b : ArrivalAt σ} {act : ActId} {root : String}
    (spares : Spares st act a root) (w : Owned)
    (same : ∀ r ∈ st.roots, σ.refValid b.history (.binding act r.1) = σ.refValid a.history (.binding act r.1)) :
    historyAfter st a b (Place.binding act root) (some (.owned w)) (.write (Place.binding act root)) = true := by
  rw [historyAfter, Bool.and_eq_true]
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
    show σ.refValid b.history q.root = (σ.refValid a.history q.root && !held.endedBy (.write (Place.binding act root)))
    rw [ended, own, same r mem, Bool.not_false, Bool.and_true]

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
  refine taken_one fun v holds covers => ?_
  obtain ⟨batch, fresh, p, place, put, entry, took, others, constants, placement, typed, _, whole⟩ := prepare_one taken v holds covers
  rw [at_] at place
  cases place
  refine ⟨batch, fresh, _, at_, put, entry, took, others, constants, placement, typed, ?_, whole⟩
  have content := value v holds covers
  rw [← evalAll_supply v st batch fresh] at content
  rw [content]
  exact spares.history w same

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
    ExitProof.declare_eq st y root x ver typed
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
  have inside : (Owned.agg heap tag parts).partAt [i] = true := by rfl
  have same : SPath.canonical [.payload variant field] st.canon = [.payload variant field] := rfl
  have steps : ([.payload variant field] : SPath).isEmpty = false := rfl
  rw [placeUnder_eq, here', now]
  refine Eq.trans (b := some ⟨(Place.binding act root).root, (Place.binding act root).path ++ [i]⟩) ?_ rfl
  simp only [projection, same, steps, content, typed, walk, inside, Bool.false_eq_true, ↓reduceIte, Option.bind_some]

/-- The arm step also applies to a transfer starting at a measured call point. -/
theorem outcome_arm_taken {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    {v site variant : String} {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts}
    {names : List String} {ty : σ.Ty} (arming : st.actsFormed [.arm v pats k site] = true)
    (pattern : pats[k]? = some (.variant variant)) (typed : st.tyOf (st.canon v) = some ty)
    (variants : σ.variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder σ st a w →
      contentIn (evalAll σ w st) (st.canon v) = some (.owned (.agg heap tag parts))) :
    let T := st.applyAll [.arm v pats k site]
    ∃ out, ActsTaken σ st [.arm v pats k site] a a held out ∧ T.roots = st.roots ∧
      T.tyOf (T.canon v) = some ty ∧
      ∀ w, out w → CoversUnder σ T a w →
        contentIn (evalAll σ w T) (T.canon v) = some (.owned (.agg heap tag parts)) := by
  intro T
  have isVal : st.isVal (st.canon v) = true := by
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at arming
    exact arming.1.1
  have taken := taken_arm (site := site) wf pattern isVal typed variants index (a := a) (prior := held)
    fun w holds covers => ⟨heap, parts, value w holds covers⟩
  refine ⟨_, taken, ?_, type_kept laws wf arming (rootless_one rfl) typed,
    rootless_kept laws taken wf arming (rootless_one rfl) value⟩
  obtain ⟨facts, shape⟩ := (arm_addsFacts st v pats k site).shape
  show (st.arm v pats k site).roots = _
  rw [shape]

/-- A read of the temporary uses the value already in the arrival. -/
theorem outcome_payload_taken {st : State σ} {b : ArrivalAt σ} {out : SValuation → Prop}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    {o ver pay variant field : String} {act : ActId} {heap : Bool} {tag i : Nat} {parts : Parts}
    {ty el : σ.Ty} {names : List String} {y : Owned}
    (readForm : (Act.read pay o [.payload variant field] : Act σ).formedIn st = true)
    (plain : st.formal? o = none) (now : st.rootVer o = some ver) (typed : st.tyOf ver = some ty)
    (loc : b.place o = some (Place.binding act o))
    (whole : b.store.root? (.binding act o) = some (.owned (.agg heap tag parts)))
    (variants : σ.variants ty = some names) (index : indexIn variant names = some tag)
    (payload : σ.payloadField ty variant field = some (i, el)) (part : parts.get? i = some (some y)) :
    let d : Act σ := .read pay o [.payload variant field]
    let T := st.perform d
    ActsTaken σ st [d] b b out (FromAct st d b b out) ∧ T.roots = st.roots ∧
      ∀ w, FromAct st d b b out w → contentIn (evalAll σ w T) (T.canon pay) = some (.owned y) ∧
        ValueTyped T w pay := by
  intro d T
  have inner : (Owned.agg heap tag parts).at? [i] = some y := by simp [Owned.at?, part]
  have got : b.store.get? ⟨.binding act o, [i]⟩ = some (.owned y) := by
    simp only [Store.get?, whole, inner, Option.map_some]
  have place : ∀ w, out w → CoversUnder σ st b w →
      placeUnder σ st w o [.payload variant field] =
        some ⟨.binding act o, [i]⟩ := fun w _ covers =>
    payload_place covers plain now typed loc whole variants index payload part
  have taken3 := taken_one (σ := σ) (st := st)
    (act := .read pay o [.payload variant field]) (a := b) (b := b) (prior := out) fun w holds covers =>
      ⟨[], fun _ _ => rfl, (read_taken laws wf readForm covers plain (place w holds covers) got).1⟩
  exact ⟨taken3, (Extend.perform_quiet laws (Extend.wellFormed_iff.1 wf) _ readForm rfl).1.roots,
    fun _ from_ => read_value laws wf readForm plain place got from_⟩

end Spared

section Outcome

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {fn : SourceFn} {stmt : Tree} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent}

variable {origin : Option (ArrivalAt (R.setting src))}

/-- Transfers include the post-call continuation as well as the initial walk. -/
theorem OnEdge.formed_prefix {acts : List (Act (R.setting src))}
    (edge : OnEdge R src f st0 acts) (accepts : R.Accepts src) (reads : R.Reads src) :
    st0.actsFormed acts = true := by
  obtain ⟨after, there⟩ := edge
  have all := transfers_formed R src accepts reads _ _ _ there
  rw [actsFormed_append, Bool.and_eq_true] at all
  exact all.1

/-- The arm of a value's variant is entered: the roots stay, and the value and
its type are what they were. -/
theorem outcome_armed_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    {v site variant : String} {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts}
    {names : List String} {ty : (R.setting src).Ty} (edge : OnEdge R src f st0 (done ++ [.arm v pats k site]))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts))) :
    ∃ out, AlongFrom R src m prior s f st0 inputs origin (done ++ [.arm v pats k site]) a out ∧
      (st0.applyAll (done ++ [.arm v pats k site])).roots = (st0.applyAll done).roots ∧
      (st0.applyAll (done ++ [.arm v pats k site])).tyOf ((st0.applyAll (done ++ [.arm v pats k site])).canon v) =
        some ty ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [.arm v pats k site])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.arm v pats k site])))
          ((st0.applyAll (done ++ [.arm v pats k site])).canon v) = some (.owned (.agg heap tag parts)) := by
  have formed := formedAt _ edge
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨before, arming⟩ := formed
  have wf := acts_wellFormed laws wf0 before
  rw [State.applyAll_append]
  obtain ⟨out, taken, rest⟩ := outcome_arm_taken laws wf arming pattern typed variants index value
  exact ⟨out, along.step taken fun _ => rfl, rest⟩

/-- A binding only the acts have comes to exist with an owned value. -/
theorem aside_declared_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o ver : String} {x : Owned} {ty : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.declare o o v ver]))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some (.owned x))
    (fits : typedHeld (R.setting src) (.owned x) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, AlongFrom R src m prior s f st0 inputs origin (done ++ [.declare o o v ver]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned x)) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.declare o o v ver])) f.readAct b o ∧
      (st0.applyAll (done ++ [.declare o o v ver])).formal? o = none ∧
      (st0.applyAll (done ++ [.declare o o v ver])).rootVer o = some ver ∧
      (st0.applyAll (done ++ [.declare o o v ver])).tyOf ver = some ty := by
  have formed := formedAt _ edge
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have declares := formed.2
  obtain ⟨c, out, taken, store, placed, _⟩ := writes.takes s f strand ready running (.declare o o v ver)
    (st0.applyAll done) a _ acc (along.inRow valid.validWith edge) trivial
    (Place.binding f.readAct o) (some (.owned x)) (a.store.setRoot (.binding f.readAct o) (some (.owned x)))
    (fun w holds covers => ⟨⟨own, at_, (value w holds covers).symm, rfl⟩, (valued_at (value w holds covers) typed fits).2⟩)
    (fun no => by cases no) rfl
  rw [State.applyAll_append]
  have along1 := fun b out => along.step (acts := [.declare o o v ver]) (b := b) (out := out)
  generalize st0.applyAll done = st at *
  have at' : c.place o = some (Place.binding f.readAct o) := by
    rw [placed]
    exact at_
  have taken' := declare_aside (h := R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace) taken at' spares
    value fun r mem => (history _ _).1.trans (valid r mem).symm
  have fresh : st.has ver = false := by
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at declares
    exact (fresh_parts declares.1.1.1).1
  exact ⟨_, _, along1 _ _ taken' fun _ => placed, placed, store, rfl, spares_declared at_ spares store placed, declared_root typed fresh⟩

/-- The acts enter the arm of a value's variant and put the value into the
binding `o`. The arrival's store then holds the value at `o`, where the row's
has nothing, its places are those before the acts, and it has the history of
the row's trace. The state has the binding, of the function's own, at the
version `ver`. -/
theorem outcome_held_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver variant : String}
    {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts} {names : List String}
    {ty : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.arm v pats k site] ++ [.declare o o v ver]))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg heap tag parts)) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, AlongFrom R src m prior s f st0 inputs origin (done ++ [.arm v pats k site] ++ [.declare o o v ver]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])) f.readAct b o ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).formal? o = none ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).rootVer o = some ver ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).tyOf ver = some ty := by
  obtain ⟨out, along1, roots, typed1, value1⟩ :=
    outcome_armed_from formedAt laws wf0 edge.before along pattern typed variants index value
  exact aside_declared_from formedAt writes ready running history edge along1 typed1 value1 fits own at_
    (fun r mem => spares r (by rw [roots] at mem; exact mem)) fun r mem => valid r (by rw [roots] at mem; exact mem)

/-- **The payload of a value's variant, read in a binding only the acts have.**
After the acts of `outcome_held` the payload is read from the binding `o`. The
arrival stays, and the read's name has the payload, a value of its type. -/
theorem outcome_read_from (formedAt : ∀ acts, OnEdge R src f st0 acts → st0.actsFormed acts = true)
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver pay variant field : String}
    {pats : List ArmPattern} {k tag i : Nat} {heap : Bool} {parts : Parts} {names : List String} {y : Owned}
    {ty el : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
      [.read pay o [.payload variant field]]))
    (along : AlongFrom R src m prior s f st0 inputs origin done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (payload : (R.setting src).payloadField ty variant field = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg heap tag parts)) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, AlongFrom R src m prior s f st0 inputs origin (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
        [.read pay o [.payload variant field]]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
        [.read pay o [.payload variant field]])) f.readAct b o ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
          [.read pay o [.payload variant field]])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])))
          ((st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])).canon pay) = some (.owned y) ∧
          ValueTyped (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])) w pay := by
  obtain ⟨b, out, along2, placed, store, past, spares2, plain, now, typed2⟩ :=
    outcome_held_from formedAt laws wf0 writes ready running history edge.before along pattern typed variants
      index value fits own at_ spares valid
  -- From here the acts before the read are any.
  generalize done ++ [.arm v pats k site] ++ [.declare o o v ver] = before at *
  have formed := formedAt _ edge
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed laws wf0 formed.1
  have readForm : (Act.read pay o [.payload variant field] : Act (R.setting src)).formedIn (st0.applyAll before) = true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  have whole : b.store.root? (.binding f.readAct o) = some (.owned (.agg heap tag parts)) := by
    rw [store]
    exact Store.root?_setRoot_self _ _ _
  obtain ⟨taken, roots, content⟩ := outcome_payload_taken (out := out) (b := b) (act := f.readAct) laws wf readForm plain now typed2
    (by rw [placed]; exact at_) whole variants index payload part
  refine ⟨b, _, along2.step taken fun _ => rfl, placed, store, past, ?_, ?_⟩
  · intro r mem
    rw [State.applyAll_append] at mem
    change r ∈ ((st0.applyAll before).perform (.read pay o [.payload variant field])).roots at mem
    rw [roots] at mem
    exact spares2 r mem
  · rw [State.applyAll_append]
    exact fun w from_ _ => content w from_

theorem outcome_armed (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {v site variant : String} {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts}
    {names : List String} {ty : (R.setting src).Ty} (edge : OnEdge R src f st0 (done ++ [.arm v pats k site]))
    (along : Along R src m prior s f st0 inputs done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts))) :
    ∃ out, Along R src m prior s f st0 inputs (done ++ [.arm v pats k site]) a out ∧
      (st0.applyAll (done ++ [.arm v pats k site])).roots = (st0.applyAll done).roots ∧
      (st0.applyAll (done ++ [.arm v pats k site])).tyOf ((st0.applyAll (done ++ [.arm v pats k site])).canon v) =
        some ty ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [.arm v pats k site])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.arm v pats k site])))
          ((st0.applyAll (done ++ [.arm v pats k site])).canon v) = some (.owned (.agg heap tag parts)) :=
  outcome_armed_from (fun acts on => by
    obtain ⟨after, there⟩ := on
    exact row.formed acts after there)
    row.laws row.wellFormed edge along pattern typed variants index value

theorem aside_declared (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o ver : String} {x : Owned} {ty : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.declare o o v ver]))
    (along : Along R src m prior s f st0 inputs done a held)
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) = some (.owned x))
    (fits : typedHeld (R.setting src) (.owned x) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, Along R src m prior s f st0 inputs (done ++ [.declare o o v ver]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned x)) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.declare o o v ver])) f.readAct b o ∧
      (st0.applyAll (done ++ [.declare o o v ver])).formal? o = none ∧
      (st0.applyAll (done ++ [.declare o o v ver])).rootVer o = some ver ∧
      (st0.applyAll (done ++ [.declare o o v ver])).tyOf ver = some ty :=
  aside_declared_from (fun acts on => by
    obtain ⟨after, there⟩ := on
    exact row.formed acts after there)
    row.writes row.ready row.at_ history edge along typed value fits own at_ spares valid

theorem outcome_held (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver variant : String}
    {pats : List ArmPattern} {k tag : Nat} {heap : Bool} {parts : Parts} {names : List String}
    {ty : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.arm v pats k site] ++ [.declare o o v ver]))
    (along : Along R src m prior s f st0 inputs done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg heap tag parts)) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, Along R src m prior s f st0 inputs (done ++ [.arm v pats k site] ++ [.declare o o v ver]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])) f.readAct b o ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).formal? o = none ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).rootVer o = some ver ∧
      (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver])).tyOf ver = some ty :=
  outcome_held_from (fun acts on => by
    obtain ⟨after, there⟩ := on
    exact row.formed acts after there)
    row.laws row.wellFormed row.writes row.ready row.at_ history edge along pattern typed variants index value fits own at_ spares valid

theorem outcome_read (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src)) {v o site ver pay variant field : String}
    {pats : List ArmPattern} {k tag i : Nat} {heap : Bool} {parts : Parts} {names : List String} {y : Owned}
    {ty el : (R.setting src).Ty}
    (edge : OnEdge R src f st0 (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
      [.read pay o [.payload variant field]]))
    (along : Along R src m prior s f st0 inputs done a held) (pattern : pats[k]? = some (.variant variant))
    (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn variant names = some tag)
    (payload : (R.setting src).payloadField ty variant field = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon v) =
        some (.owned (.agg heap tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg heap tag parts)) ty = true) (own : referentBinding o = none)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a) :
    ∃ b out, Along R src m prior s f st0 inputs (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
        [.read pay o [.payload variant field]]) b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct o) (some (.owned (.agg heap tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      Spares (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
        [.read pay o [.payload variant field]])) f.readAct b o ∧
      ∀ w, out w → CoversUnder (R.setting src) (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
          [.read pay o [.payload variant field]])) b w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])))
          ((st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])).canon pay) = some (.owned y) ∧
          ValueTyped (st0.applyAll (done ++ [.arm v pats k site] ++ [.declare o o v ver] ++
            [.read pay o [.payload variant field]])) w pay :=
  outcome_read_from (fun acts on => by
    obtain ⟨after, there⟩ := on
    exact row.formed acts after there)
    row.laws row.wellFormed row.writes row.ready row.at_ history edge along pattern typed variants index payload part value fits own at_ spares valid

end Outcome

end FormsProof

end Kernel
