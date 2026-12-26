import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.History
import Whitefoot.StateProof.Edges

/-!
# The acts a form of a statement adds itself (part L8, #2000)

Between the walks and the writes of a row, its edge has acts that change no
store: a branch's condition, the arm a selection enters, a root that leaves
scope. Each is taken where it stands (`taken_branch`, `taken_arm`), the last
with another history (`taken_leave`), and the versions of the reference
parameters' referents follow the store after it as before (`versions_leave`,
`versions_facts`).
-/

namespace Kernel

namespace FormsProof

open StateProof

variable {σ : StateSetting}

theorem supply_nil (v : SValuation) : v.supply [] = v := rfl

/-- An act that takes no input of its own is taken where every valuation the
run admits takes it. -/
theorem taken_here {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (here : ∀ v, prior v → CoversUnder σ st a v → ActTaken σ st v a b act) :
    ActsTaken σ st [act] a b prior (FromAct st act a b prior) :=
  taken_one fun v holds covers => ⟨[], fun _ _ => rfl, by rw [supply_nil]; exact here v holds covers⟩

/-- What an act without inputs of its own admits after it covers what it
admitted before, with the same contents of the nodes that were there. -/
theorem fromAct_keeps {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop} {w : SValuation}
    (h : FromAct st act a b prior w) : ∃ v, prior v ∧ CoversUnder σ st a v ∧ KeepsInputs st v w := by
  obtain ⟨v, batch, holds, covers, fresh, _, keeps, _⟩ := h
  refine ⟨v, holds, covers, fun n mem => ?_⟩
  rw [← keeps n mem, evalAll_supply v st batch fresh]

/-! ## A root leaves scope -/

/-- For any choice of valid references at some roots, a trace has it: one that
binds just those. -/
theorem trace_of_valid (want : Root → Bool) (roots : List Root) :
    ∃ t : Array Event, ∀ r ∈ roots, Kernel.refValid t r = want r := by
  have binds : ∀ (l : List Root) (t : Array Event) (r : Root),
      Kernel.refValid (l.foldl (fun t q => t.push (⟨[], .refBind q [] ⟨none, []⟩, [], false⟩ : Event)) t) r =
        (Kernel.refValid t r || l.contains r) := by
    intro l
    induction l with
    | nil => intro t r; simp
    | cons q l ih =>
      intro t r
      rw [List.foldl_cons, ih]
      by_cases same : q = r
      · subst same
        rw [refValid_push_bind t (⟨[], .refBind q [] ⟨none, []⟩, [], false⟩ : Event) rfl]
        simp
      · rw [DescribeProof.valid_after_bind (e := ⟨[], .refBind q [] ⟨none, []⟩, [], false⟩) rfl same]
        have other : r ≠ q := fun e => same e.symm
        simp [other]
  have empty : ∀ r, Kernel.refValid (#[] : Array Event) r = false := by
    intro r
    cases h : Kernel.refValid (#[] : Array Event) r with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, last⟩ := ConsumeKeeps.lastBind_of_valid h
      simp [lastBind] at last
  refine ⟨_, fun r mem => (binds (roots.filter want) #[] r).trans ?_⟩
  rw [empty, Bool.false_or]
  cases w : want r <;> simp [List.mem_filter, mem, w]

/-- A setting that reads the trace has a history for a root's leaving scope. -/
theorem history_leaves {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) (st : State σ) (root : String)
    (a : ArrivalAt σ) : ∃ h, historyLeft st a { a with history := h } root = true := by
  obtain ⟨t, valid⟩ := trace_of_valid
    (fun r => σ.refValid a.history r &&
      !(a.store.get? ⟨r, []⟩).any fun held => held.endedBy (.scopeEnd (a.leaving root)))
    (st.roots.filterMap fun x => (a.place x.1).map (·.root))
  refine ⟨hist t, ?_⟩
  simp only [historyLeft, validAfter, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro r mem q at_
  refine .inr fun held there => ?_
  cases owned : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    obtain ⟨qr, path⟩ := q
    have whole : path = [] := by
      cases path with
      | nil => rfl
      | cons i rest =>
        exfalso
        cases found : a.store.root? qr with
        | none => simp [Store.get?, found] at there
        | some x =>
          cases x with
          | owned v =>
            have there : (v.at? (i :: rest)).map Held.owned = some held := by
              simpa [Store.get?, found] using there
            obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 there
            simp [Held.targets] at owned
          | _ => simp [Store.get?, found] at there
    subst whole
    have now := valid qr (List.mem_filterMap.2 ⟨r, mem, by simp [at_]⟩)
    show σ.refValid (hist t) qr = (σ.refValid a.history qr && !held.endedBy (.scopeEnd (a.leaving root)))
    rw [(reads t qr).1, now]
    simp only [there, Option.any_some]

theorem taken_leave {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) (st : State σ) (root : String)
    (a : ArrivalAt σ) (prior : SValuation → Prop) :
    ∃ h, ActsTaken σ st [.leave root] a { a with history := h } prior
      (FromAct st (.leave root) a { a with history := h } prior) := by
  obtain ⟨h, left⟩ := history_leaves reads st root a
  refine ⟨h, taken_here fun v _ _ => ⟨rfl, fun n mem gone => ?_, left⟩⟩
  have known : st.has n.name = true := has_of_mem (show n ∈ st.nodes from mem)
  rw [known] at gone
  cases gone

theorem leave_formal? {st : State σ} {root r : String} (ne : r ≠ root) : (st.leave root).formal? r = st.formal? r := by
  rw [formal?_eq, formal?_eq]
  have known : (st.leave root).known.lookup r = st.known.lookup r := lookup_filter_ne root r ne st.known
  have names : (st.leave root).names.any (·.2 == r) = st.names.any (·.2 == r) := by
    show (st.names.filter (·.2 != root)).any (·.2 == r) = _
    rw [List.any_filter]
    congr 1
    funext e
    cases he : e.2 == r with
    | false => simp
    | true =>
      have : e.2 ≠ root := by
        rw [beq_iff_eq.1 he]
        exact ne
      simp [this]
  rw [known, names]

/-! ## A branch and an arm -/

theorem taken_branch {st : State σ} {c site : String} {truth : Bool} {a : ArrivalAt σ} {prior : SValuation → Prop}
    (typed : st.tyOf (st.canon c) = some σ.truth)
    (holds : ∀ v, prior v → CoversUnder σ st a v →
      contentIn (evalAll σ v st) (st.canon c) = some (.owned (Owned.bool truth))) :
    ActsTaken σ st [.branch c truth site] a a prior (FromAct st (.branch c truth site) a a prior) :=
  taken_here fun v h covers => ⟨holds v h covers, typed, rfl⟩

/-- The arm that names a variant is taken where the scrutinee holds it. -/
theorem taken_arm {st : State σ} (formed : st.WellFormed = true) {s site name : String} {pats : List ArmPattern}
    {k : Nat} (pattern : pats[k]? = some (.variant name)) (value : st.isVal (st.canon s) = true)
    {ty : σ.Ty} {names : List String} {i : Nat} (typed : st.tyOf (st.canon s) = some ty)
    (variants : σ.variants ty = some names) (index : indexIn name names = some i) {a : ArrivalAt σ}
    {prior : SValuation → Prop}
    (holds : ∀ v, prior v → CoversUnder σ st a v → ∃ heap parts,
      contentIn (evalAll σ v st) (st.canon s) = some (.owned (.agg heap i parts))) :
    ActsTaken σ st [.arm s pats k site] a a prior (FromAct st (.arm s pats k site) a a prior) := by
  refine taken_here fun v h covers => ⟨rfl, fun fact mem new => ?_⟩
  have stated : fact.stated = .rel (.isV (.name (st.canon s)) false name) := by
    have mem : fact ∈ (st.arm s pats k site).facts := mem
    simp only [State.arm, pattern] at mem
    unfold State.addFact at mem
    split at mem
    · have := List.all_eq_true.1 new fact mem
      simp at this
    · rcases List.mem_append.1 mem with mem | mem
      · have := List.all_eq_true.1 new fact mem
        simp at this
      · rw [List.mem_singleton] at mem
        rw [mem]
  obtain ⟨heap, parts, content⟩ := holds v h covers
  obtain ⟨e, found, held, type⟩ := value_entry formed v a.entry a.store a.history value content
  rw [typed] at type
  rw [stated]
  show evalRel σ.toRelSetting _ _ = some true
  rw [StateProof.evalRel_isV (k := i) (L := names) (by rfl) found (by rw [← Option.some.inj type]; exact variants) held index]
  simp

/-! ## The versions follow the store still -/

/-- The captures of the reference parameters whose referents a state's roots
are. -/
def capturesOf (st : State σ) (memo : List (String × Option Held)) : List (String × FormalReads × Held) :=
  st.roots.filterMap fun x => (st.formal? x.1).bind fun d => (contentIn memo d.capture).map fun h => (x.1, d, h)

/-- What `versionsFollow` asks of one root. -/
def rootFollows (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (memo : List (String × Option Held))
    (captures : List (String × FormalReads × Held)) (r ver : String) : Bool :=
  match st.formal? r with
  | none => (rootProblems σ st a memo r ver).isEmpty
  | some d =>
    match contentIn memo d.capture with
    | none => false
    | some h =>
      let elsewhere := captures.flatMap fun (r', d', h') => if r' == r || d'.writes.isEmpty then [] else heldPlaces h'
      let free := fun (q : Path) => (h.placeBelow q).any fun p => elsewhere.any (·.covers p)
      match contentValue memo ver, captureContents a.store h with
      | some x, some y => ownedAlike free [] x y
      | none, none => true
      | _, _ => free []

theorem versionsFollow_eq (st : State σ) (v : SValuation) (a : ArrivalAt σ) :
    versionsFollow σ st v a =
      st.roots.all fun x => rootFollows σ st a (evalAll σ v st) (capturesOf st (evalAll σ v st)) x.1 x.2 := rfl

/-- Facts are nothing the versions read. -/
theorem versions_facts (st : State σ) (facts : List Fact) (v : SValuation) (a : ArrivalAt σ) :
    versionsFollow σ { st with facts } v a = versionsFollow σ st v a := rfl

private theorem filterMap_left_out {α β : Type} (q : α → Bool) (g g' : α → Option β)
    (same : ∀ x, q x = true → g' x = g x) (gone : ∀ x, q x = false → g x = none) :
    ∀ l : List α, (l.filter q).filterMap g' = l.filterMap g
  | [] => rfl
  | x :: l => by
    have ih := filterMap_left_out q g g' same gone l
    cases h : q x with
    | true => rw [List.filter_cons_of_pos h, List.filterMap_cons, List.filterMap_cons, same x h, ih]
    | false => rw [List.filter_cons_of_neg (by simp [h]), List.filterMap_cons, gone x h, ih]

/-- A root of the function's own that leaves scope takes nothing from the
others: no reference parameter's referent is read through it. -/
theorem versions_leave {st : State σ} {root : String} (own : st.formal? root = none) {v : SValuation}
    {a : ArrivalAt σ} (h : versionsFollow σ st v a = true) : versionsFollow σ (st.leave root) v a = true := by
  have contents : evalAll σ v (st.leave root) = evalAll σ v st := evalAll_of_nodes v rfl
  have captures : capturesOf (st.leave root) (evalAll σ v st) = capturesOf st (evalAll σ v st) := by
    refine filterMap_left_out (fun x : String × String => x.1 != root) _ _ (fun x ne => ?_) (fun x eq => ?_) st.roots
    · rw [leave_formal? (by simpa using ne)]
    · have eq : x.1 = root := by simpa using eq
      rw [eq, own]
      rfl
  rw [versionsFollow_eq] at h ⊢
  rw [contents, captures]
  refine List.all_eq_true.2 fun x mem => ?_
  obtain ⟨mem, ne⟩ := List.mem_filter.1 (show x ∈ st.roots.filter (·.1 != root) from mem)
  have ne : x.1 ≠ root := by simpa using ne
  have here := List.all_eq_true.1 h x mem
  have formal := leave_formal? (st := st) ne
  unfold rootFollows at here ⊢
  rw [formal]
  cases d : st.formal? x.1 with
  | some d =>
    rw [d] at here
    exact here
  | none =>
    rw [d] at here
    dsimp only at here ⊢
    unfold rootProblems placedRootProblems at here ⊢
    rw [formal]
    rw [d] at here ⊢
    exact here

end FormsProof

end Kernel
