import Whitefoot.DescribeProof.Compose
import Whitefoot.DescribeProof.Forms.Walks

/-!
# A row beside the acts of its edge (part L8, #2000)

A statement's row is executed from the store of an arrival, and the acts of
its edge are taken from the same arrival. `Along` is a point part of the way:
some acts of the edge are taken, and the row has executed as far. `Does` says
what the rest of the row comes to from there: a control the caller names, or a
stop, which is at an undefined site where its reason is an operation's. Its
rules follow the row, one for a walk (`does_expr`, `does_place`) and one for a
write (`does_write`), each taking the acts of its part; so a
form of a statement is these rules in the order of its row.
-/

namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## Acts after acts -/

section Acts

variable {σ : StateSetting}

theorem applyAll_append (st : State σ) (xs ys : List (Act σ)) :
    st.applyAll (xs ++ ys) = (st.applyAll xs).applyAll ys := by
  simp only [State.applyAll, List.foldl_append]

theorem taken_append {st : State σ} {xs ys : List (Act σ)} {a b c : ArrivalAt σ} {prior mid out : SValuation → Prop}
    (first : ActsTaken σ st xs a b prior mid) (second : ActsTaken σ (st.applyAll xs) ys b c mid out) :
    ActsTaken σ st (xs ++ ys) a c prior out := by
  induction first with
  | nil => exact second
  | cons st act acts a a' a'' prior out here _ ih => exact .cons st act (acts ++ ys) a a' c prior _ here (ih second)

theorem taken_split {st : State σ} (xs : List (Act σ)) {ys : List (Act σ)} {a c : ArrivalAt σ}
    {prior out : SValuation → Prop} (h : ActsTaken σ st (xs ++ ys) a c prior out) :
    ∃ b mid, ActsTaken σ st xs a b prior mid ∧ ActsTaken σ (st.applyAll xs) ys b c mid out := by
  induction xs generalizing st a prior with
  | nil => exact ⟨a, prior, .nil st a prior, h⟩
  | cons x xs ih =>
    cases h with
    | cons _ _ _ _ a' _ _ _ here rest =>
      obtain ⟨b, mid, one, two⟩ := ih rest
      exact ⟨b, mid, .cons st x xs a a' b prior mid here one, two⟩

/-- One act, taken under every valuation admitted so far. -/
theorem taken_one {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior : SValuation → Prop}
    (here : ∀ v, prior v → CoversUnder σ st a v → ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act) :
    ActsTaken σ st [act] a b prior (FromAct st act a b prior) :=
  .cons st act [] a b b prior _ here (.nil _ b _)

end Acts

/-! ## Part of the way along an edge -/

section Way

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)}

theorem standing_run {act : ActId} {p : SPt} (h : R.Standing src m prior s act p a inputs) :
    R.Run src p a inputs := by
  obtain ⟨a0, traced, same | ⟨g, _, _, _, took, keeps⟩⟩ := h
  · rw [same]
    exact traced_run traced
  · exact .others p a0 a inputs (traced_run traced) keeps.1 keeps.2.1 took keeps.2.2

variable (R src m prior s f st0 inputs) in
/-- The strand's activation stands at the point of its frame `f`, whose state
is `st0`, and the acts `done` are taken from there, to the arrival `a`. -/
structure Along (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) :
    Prop where
  state : R.stateAt src (SPt.of f.point) = some st0
  stands : R.Standing src m prior s f.act (SPt.of f.point) (R.reading src m prior s f) inputs
  taken : ActsTaken (R.setting src) st0 done (R.reading src m prior s f) a inputs held

variable (R src f st0) in
/-- The acts of an edge from the point begin with `acts`. -/
def OnEdge (acts : List (Act (R.setting src))) : Prop :=
  ∃ after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src)

theorem OnEdge.before {xs ys : List (Act (R.setting src))} (h : OnEdge R src f st0 (xs ++ ys)) :
    OnEdge R src f st0 xs := by
  obtain ⟨after, edge⟩ := h
  exact ⟨ys ++ after, by rw [← List.append_assoc]; exact edge⟩

theorem Along.start (state : R.stateAt src (SPt.of f.point) = some st0)
    (stands : R.Standing src m prior s f.act (SPt.of f.point) (R.reading src m prior s f) inputs) :
    Along R src m prior s f st0 inputs [] (R.reading src m prior s f) inputs :=
  ⟨state, stands, .nil _ _ _⟩

theorem Along.step (h : Along R src m prior s f st0 inputs done a held) {acts : List (Act (R.setting src))}
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (more : ActsTaken (R.setting src) (st0.applyAll done) acts a b held out) :
    Along R src m prior s f st0 inputs (done ++ acts) b out :=
  ⟨h.state, h.stands, taken_append h.taken more⟩

theorem Along.inRow (h : Along R src m prior s f st0 inputs done a held) {acts : List (Act (R.setting src))}
    (edge : OnEdge R src f st0 (done ++ acts)) : InRow R src m prior s f acts (st0.applyAll done) a held := by
  obtain ⟨after, edge⟩ := edge
  exact ⟨st0, done, after, inputs, edge, h.state, rfl, h.stands, h.taken⟩

/-- A site that is undefined after the acts of a walk is so after all the acts
of the edge up to it: the walk's last act is the last of those. -/
theorem undefined_after {σ : StateSetting} {st : State σ} {v : SValuation} {pre rest : List (Act σ)} {act : Act σ}
    (before : List (Act σ)) (h : UndefinedBefore σ st v pre rest act) :
    UndefinedBefore σ st v (before ++ pre) rest act := by
  rcases h with here | ⟨names, past, ⟨init, last, eq, gives⟩, apart⟩
  · exact .inl here
  · exact .inr ⟨names, past, ⟨before ++ init, last, by rw [eq, List.append_assoc], gives⟩, apart⟩

/-- An act of the edge that no store admits after those taken is a site the
program reaches, whatever the acts `rest` between them are. -/
theorem Along.site (h : Along R src m prior s f st0 inputs done a held) {rest : List (Act (R.setting src))}
    {act : Act (R.setting src)} (edge : OnEdge R src f st0 (done ++ rest ++ [act]))
    (undefined : ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      UndefinedBefore (R.setting src) (st0.applyAll done) v done rest act) : R.SiteReached src := by
  obtain ⟨after, edge⟩ := edge
  exact ⟨SPt.of f.point, st0, _, done, rest, after, act, R.reading src m prior s f, a, inputs, held, edge, h.state,
    standing_run h.stands, by simp, h.taken, undefined⟩

/-! ## What the rest of a row comes to -/

/-- Executed from the store `t`, the row ends in a store and a control of
which `Post` holds, or stops; where it stops for a reason of an operation's,
`Site` holds. -/
def Does {P : Type} (r : StrandReach) (Post : Store → Control P → Prop) (Site : Prop) (row : Row P) (t : Store) :
    Prop :=
  ∀ acc, (∀ t' events c, execRow r row t acc = .ok t' events c → Post t' c) ∧
    ∀ why, execRow r row t acc = .stuck why → stuckOwner why = some .operations → Site

variable {P : Type} {r : StrandReach} {Post : Store → Control P → Prop} {Site : Prop} {t : Store}

theorem does_finish {c : Control P} (h : Post t c) : Does r Post Site (.finish c) t := by
  intro acc
  refine ⟨fun t' events c' eq => ?_, fun why eq => ?_⟩
  · simp only [execRow, RowResult.ok.injEq] at eq
    obtain ⟨rfl, _, rfl⟩ := eq
    exact h
  · simp [execRow] at eq

theorem does_outside {why : String} (h : stuckOwner why = some .operations → Site) :
    Does r Post Site (.outside why) t := by
  intro acc
  refine ⟨fun t' events c' eq => ?_, fun why' eq => ?_⟩
  · simp [execRow] at eq
  · simp only [execRow, RowResult.stuck.injEq] at eq
    rw [← eq]
    exact h

/-- A walk, then what the rest of the row does with the value. -/
theorem does_walk {α : Type} {W : (α → Row P) → Row P} {k : α → Row P} {fin : WalkEnd α} (walk : Walks r t W fin)
    (rest : ∀ t' events x, fin = .gives t' events x → Does r Post Site (k x) t')
    (stop : ∀ why, fin = .stops why → stuckOwner why = some .operations → Site) :
    Does r Post Site (W k) t := by
  intro acc
  cases fin with
  | gives t' events x =>
    have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k x) t' (acc ++ events) := walk
    rw [walk]
    exact rest t' events x rfl (acc ++ events)
  | stops why =>
    have walk : ∀ k acc, execRow r (W k) t acc = .stuck why := walk
    rw [walk]
    refine ⟨fun _ _ _ eq => (by cases eq), fun why' eq => ?_⟩
    cases eq
    exact stop why rfl

/-- A row that executes is what it does. -/
theorem Does.ok {row : Row P} (h : Does r Post Site row t) {acc : List RowEvent} {t' : Store}
    {events : List RowEvent} {c : Control P} (eq : execRow r row t acc = .ok t' events c) : Post t' c :=
  (h acc).1 t' events c eq

/-! ## The rules -/

section Rules

variable {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree} {rd : ActReads (R.setting src)} {fuel : Nat}
  {acts : List (Act (R.setting src))} {Post : Store → Control SourcePt → Prop}

/-- What a walk's end says of its acts, for the edge they are on: a value,
with the acts taken in the store the walk left, or a site. -/
theorem walked {α : Type} {says : ArrivalAt (R.setting src) → SValuation → α → Prop} {target : List ActPath}
    {fin : WalkEnd α} (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts))
    (uses : target ≠ [] → ∃ act p, p ∈ target ∧ act.place? = some p ∧ OnEdge R src f st0 (done ++ acts ++ [act]))
    (took : WalkTaken (st0.applyAll done) acts a held says target fin) :
    (∀ t' events x, fin = .gives t' events x → ∃ b out, Along R src m prior s f st0 inputs (done ++ acts) b out ∧
        ActsTaken (R.setting src) (st0.applyAll done) acts a b held out ∧ b.store = t' ∧ ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v → says b v x) ∧
      ∀ why, fin = .stops why → stuckOwner why = some .operations → R.SiteReached src := by
  refine ⟨fun t' events x eq => ?_, fun why eq owner => ?_⟩
  · subst eq
    obtain ⟨b, out, taken, store, value⟩ := took
    exact ⟨b, out, along.step taken, taken, store, by rw [applyAll_append]; exact value⟩
  · subst eq
    rcases took owner with ⟨pre, rest, act, post, b, out, rfl, taken, undefined⟩ |
        ⟨pre, rest, b, out, rfl, taken, ne, undefined⟩
    · refine (along.step taken).site (rest := rest) (act := act) ?_ (by
        rw [applyAll_append]
        exact fun v holds covers => undefined_after done (undefined v holds covers))
      exact OnEdge.before (ys := post) (by simpa using edge)
    · obtain ⟨act, p, mem, place, used⟩ := uses ne
      refine (along.step taken).site (rest := rest) (act := act) (by simpa using used) ?_
      rw [applyAll_append]
      exact fun v holds covers => undefined_after done (undefined v holds covers act p mem place)

/-- An expression of the statement, evaluated: its acts are taken, and the name
they give its value has it. -/
theorem does_expr (expressions : ExpressionsTake R src env entryStart m prior) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {e : Tree}
    (inside : WalkedIn tree e) {name x : String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel name e =
      some (acts, x))
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts))
    {k : Held → Row SourcePt}
    (rest : ∀ h b out, Along R src m prior s f st0 inputs (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        contentIn (evalAll (R.setting src) v (st0.applyAll (done ++ acts))) ((st0.applyAll (done ++ acts)).canon x) =
          some h) →
      Does strand.reach Post (R.SiteReached src) (k h) b.store) :
    Does strand.reach Post (R.SiteReached src) (withExpr (R.params src) (R.source src) f.act rd.names fuel e k)
      a.store := by
  obtain ⟨fin, walk⟩ := ends_expr (P := SourcePt) (r := strand.reach) (R.params src) (R.source src) f.act rd.names
    fuel e a.store
  obtain ⟨value, stop⟩ := walked along edge (fun ne => absurd rfl ne)
    (expressions.values s f strand ready at_ fn fn_ tree rd fuel reads e inside name acts x gives _ a held
      (along.inRow edge) fin walk)
  refine does_walk walk (fun t' events h eq => ?_) stop
  obtain ⟨b, out, along', taken, store, says⟩ := value t' events h eq
  rw [← store]
  exact rest h b out along' taken (by rw [applyAll_append] at says ⊢; exact says)

/-- A place of the statement, found: its acts are taken, and it is the storage
they name where the store has one there. The act after them uses it. -/
theorem does_place (expressions : ExpressionsTake R src env entryStart m prior) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reads : (tree, rd, fuel) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {p : Tree}
    (inside : p ∈ tree.own) (place : p.prod = "place") {name : String} {q : PlaceAt}
    (gives : placeActs rd name fuel p = some (acts, q)) (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ acts))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {k : Place → Row SourcePt}
    (rest : ∀ h b out, Along R src m prior s f st0 inputs (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h = true → q.Is (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (R.SiteReached src) (k h) b.store) :
    Does strand.reach Post (R.SiteReached src) (withPlace (R.params src) (R.source src) f.act rd.names fuel p k)
      a.store := by
  obtain ⟨fin, walk⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src) f.act rd.names
    fuel p a.store
  obtain ⟨value, stop⟩ := walked along edge uses
    (expressions.places s f strand ready at_ fn fn_ tree rd fuel reads p inside place name acts q gives _ a held
      (along.inRow edge) fin walk)
  refine does_walk walk (fun t' events h eq => ?_) stop
  obtain ⟨b, out, along', taken, store, says⟩ := value t' events h eq
  rw [← store]
  exact rest h b out along' taken (by rw [applyAll_append] at says ⊢; exact says)

/-- A write whose act names its place, where the store has one there, and its
content. -/
theorem does_write (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f)
    (plain : strand.reach.redirect = []) {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ [act]))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act)
    (rest : ∀ b out, Along R src m prior s f st0 inputs (done ++ [act]) b out → a.store.put p (some h) = some b.store →
      Does strand.reach Post (R.SiteReached src) next b.store) :
    Does strand.reach Post (R.SiteReached src) (.write p h next) a.store := by
  have same : p.redirectBy strand.reach.redirect = p := by rw [plain]; rfl
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → R.SiteReached src := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  intro acc
  cases hd : ({ kind := .write, place := p } : Access).defined a.store strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    have exists_ : a.store.placeExists p = true := by
      simp only [Access.defined, Bool.and_eq_true] at hd
      exact hd.1.1
    cases hp : a.store.put p (some h) with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | some store =>
      obtain ⟨b, out, taken, eqs, _⟩ := writes s f ready act (st0.applyAll done) a held (along.inRow edge) p (some h)
        store (written exists_) hp
      have rest := rest b out (along.step taken) (by rw [eqs]; exact hp)
      rw [eqs] at rest
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · exact (rest _).1 t' events c eq
      · exact (rest _).2 why eq

end Rules

end Way

end FormsProof

end Kernel
