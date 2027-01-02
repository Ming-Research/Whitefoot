module

public import Whitefoot.OwnProofs.NamedSteps
public import Whitefoot.OwnProofs.RowFormedStep

/-!
# A row's step under other root names

`RowAlong.run` compares the results of two rows that make the same accesses
under two namings, each store up to the order of its roots. Here the second
store is the first one renamed, so the machines after the row are a reading of
each other (`Reading`), with the events and the claims of the row. The controls
of `NamedSteps.lean` go on from there, and those of an atomic statement, which
also changes what a strand waits for and holds.
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P Q : Type} {g : Root → Root} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
  {m m' : Machine P} {n : Machine Q}

/-! ## The store after a row -/

private theorem named_put (R : Names g) {ok : Held → Prop} (owned : ∀ v, ok (.owned v)) {s t : Store} {p : Place}
    {w : Option Held} (seen : NamedAs g ok s (s.renamed g)) (fine : ∀ v, w = some v → ok v) (put : s.put p w = some t) :
    (s.renamed g).put (p.renamed g) (w.map (Held.renamed g)) = some (t.renamed g) ∧
      NamedAs g ok t (t.renamed g) := by
  have same : (s.renamed g).put (p.renamed g) (w.map (Held.renamed g)) = some (t.renamed g) :=
    (s.put_renamed R.inj p w).trans (congrArg (Option.map (Store.renamed g)) put)
  refine ⟨same, ?_⟩
  rcases seen.put R.inj owned p w fine with ⟨no, _⟩ | ⟨s', t', first, second, next⟩
  · rw [put] at no
    cases no
  · rw [put] at first
    rw [same] at second
    cases first
    cases second
    exact next

/-- From a store and the same store renamed, two rows along the names end with
a store and the same store renamed. -/
theorem renamed_store (R : Names g) {ok : Held → Prop} (owned : ∀ v, ok (.owned v)) {D : String → Control Q → Prop}
    {C : Control Q → Control Q → Prop} {r : StrandReach} (straight : r.redirect = []) {row row' : Row Q}
    (along : RowAlong g ok D C row row') :
    ∀ {s t : Store} {acc acc' es : List RowEvent} {c : Control Q}, NamedAs g ok s (s.renamed g) →
      execRow r row s acc = .ok t es c → ∃ es' c', execRow r row' (s.renamed g) acc' = .ok (t.renamed g) es' c' := by
  have to : ∀ q : Place, q.redirectBy r.redirect = q := by
    rw [straight]
    exact fun _ => rfl
  induction along with
  | read p _ ih =>
    intro s t acc acc' es c seen ran
    simp only [execRow, to] at ran ⊢
    split at ran <;> try contradiction
    rename_i v def_ held
    have def' : Access.defined { kind := .read, place := p.renamed g } (s.renamed g) r.holding = true :=
      (seen.defined R.map { kind := .read, place := p } r.holding).trans def_
    simp only [def', (s.get?_renamed R.inj p).trans (congrArg (Option.map (Held.renamed g)) held), Option.map_some]
    exact ih v (seen.got owned held) seen ran
  | consume p mark _ ih =>
    intro s t acc acc' es c seen ran
    simp only [execRow, to] at ran ⊢
    split at ran <;> try contradiction
    rename_i v u def_ held put
    have def' : Access.defined { kind := .consume, place := p.renamed g, updateTarget := mark } (s.renamed g)
        r.writeHolding = true :=
      (seen.defined R.map { kind := .consume, place := p, updateTarget := mark } r.writeHolding).trans def_
    obtain ⟨put', next⟩ := named_put (w := none) R owned seen (fun _ e => by cases e) put
    rw [Option.map_none] at put'
    simp only [def', (s.get?_renamed R.inj p).trans (congrArg (Option.map (Held.renamed g)) held), Option.map_some,
      put']
    exact ih v (seen.got owned held) next ran
  | write p v fine _ ih =>
    intro s t acc acc' es c seen ran
    simp only [execRow, to] at ran ⊢
    split at ran <;> try contradiction
    rename_i u def_ put
    have def' : Access.defined { kind := .write, place := p.renamed g } (s.renamed g) r.writeHolding = true :=
      (seen.defined R.map { kind := .write, place := p } r.writeHolding).trans def_
    obtain ⟨put', next⟩ := named_put R owned seen (fun _ e => by cases e; exact fine) put
    rw [Option.map_some] at put'
    simp only [def', put']
    exact ih next ran
  | claim p update_ kept _ ih =>
    intro s t acc acc' es c seen ran
    simp only [execRow, to] at ran ⊢
    split at ran <;> try contradiction
    rename_i v def_ held
    have def' : Access.defined { kind := .write, place := p.renamed g, claim := true } (s.renamed g)
        r.writeHolding = true :=
      (seen.defined R.map { kind := .write, place := p, claim := true } r.writeHolding).trans def_
    have fine := seen.got owned held
    simp only [def', (s.get?_renamed R.inj p).trans (congrArg (Option.map (Held.renamed g)) held), Option.map_some,
      update_ v fine]
    split at ran
    · rename_i none_
      simp only [none_, Option.map_none]
      exact ih v fine seen ran
    · rename_i w new
      split at ran <;> try contradiction
      rename_i u put
      obtain ⟨put', next⟩ := named_put R owned seen (fun _ e => by cases e; exact kept v w fine new) put
      rw [Option.map_some] at put'
      simp only [new, Option.map_some, put']
      exact ih v fine next ran
  | outside why =>
    intro s t acc acc' es c _ ran
    cases ran
  | refused _ =>
    intro s t acc acc' es c _ ran
    cases ran
  | finish _ =>
    intro s t acc acc' es c _ ran
    cases ran
    exact ⟨_, _, rfl⟩

/-! ## The machine after a row -/

theorem accesses_renamed : ∀ es : List RowEvent,
    RowEvent.accesses (es.map (RowEvent.renamed g)) = (RowEvent.accesses es).map (Access.renamed g)
  | [] => rfl
  | .access a _ :: es => congrArg (a.renamed g :: ·) (accesses_renamed es)
  | .refBind _ _ _ :: es => accesses_renamed es

theorem shared_renamed (R : Names g) (a : Access) : (a.renamed g).shared = a.shared := by
  obtain ⟨kind, ⟨r, path⟩, claim, mark, deferred⟩ := a
  cases r with
  | binding b x =>
    obtain ⟨c, e⟩ := R.map.binding b x
    simp only [Access.shared, Access.renamed, Place.renamed, e]
  | state o => simp only [Access.shared, Access.renamed, Place.renamed, R.map.state]
  | constant x => simp only [Access.shared, Access.renamed, Place.renamed, R.map.constant]
  | frozen o => simp only [Access.shared, Access.renamed, Place.renamed, R.map.frozen]
  | word o => simp only [Access.shared, Access.renamed, Place.renamed, R.map.word]

/-- The shared effects of a row are as many under the other names. -/
theorem effects_renamed (R : Names g) (es : List Access) :
    ((es.map (Access.renamed g)).filter Access.shared).map (fun _ => Effect.shared) =
      (es.filter Access.shared).map fun _ => Effect.shared := by
  rw [List.filter_map, List.map_map]
  have same : Access.shared ∘ Access.renamed g = Access.shared := funext fun a => shared_renamed R a
  rw [same]
  rfl

private theorem Reading.claimed (h : Reading g f m n) (R : Names g) (a : Access) :
    Reading g f (m.noteClaims [a]) (n.noteClaims [a.renamed g]) := by
  obtain ⟨kind, ⟨r, path⟩, claim, mark, deferred⟩ := a
  cases r with
  | binding b x =>
    obtain ⟨c, e⟩ := R.map.binding b x
    simp only [Machine.noteClaims, List.foldl_cons, List.foldl_nil, Access.renamed, Place.renamed, e]
    cases claim <;> exact h
  | state o =>
    simp only [Machine.noteClaims, List.foldl_cons, List.foldl_nil, Access.renamed, Place.renamed, R.map.state]
    cases claim <;> exact h
  | constant x =>
    simp only [Machine.noteClaims, List.foldl_cons, List.foldl_nil, Access.renamed, Place.renamed, R.map.constant]
    cases claim <;> exact h
  | frozen o =>
    simp only [Machine.noteClaims, List.foldl_cons, List.foldl_nil, Access.renamed, Place.renamed, R.map.frozen]
    cases claim <;> exact h
  | word o =>
    simp only [Machine.noteClaims, List.foldl_cons, List.foldl_nil, Access.renamed, Place.renamed, R.map.word]
    cases claim with
    | false => exact h
    | true =>
      cases found : m.obj? o with
      | none =>
        simp only [found, (h.obj o).trans found]
        exact h
      | some ob =>
        simp only [found, (h.obj o).trans found]
        exact h.setObj o { ob with claims := ob.claims + 1 }

theorem Reading.claims (R : Names g) : ∀ (accs : List Access) {m : Machine P} {n : Machine Q}, Reading g f m n →
    Reading g f (m.noteClaims accs) (n.noteClaims (accs.map (Access.renamed g)))
  | [], _, _, h => h
  | a :: accs, _, _, h => Reading.claims R accs (h.claimed R a)

/-- The two machines just after the row, before its control. -/
theorem Reading.afterRow (h : Reading g f m n) (R : Names g) {t : Store} (acts : t.acts = m.store.acts)
    (y y' : StrandId) (es : List RowEvent) :
    Reading g f (m.afterRow y t es) (n.afterRow y' (t.renamed g) (es.map (RowEvent.renamed g))) := by
  unfold Machine.afterRow
  rw [accesses_renamed]
  exact Reading.claims R _ ((h.edit acts).emit y y' _ _)

/-- A row and the row along the names, each from its machine. -/
theorem Reading.row (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {ok : Held → Prop}
    (owned : ∀ v, ok (.owned v)) {X : Type} {D : String → Control X → Prop} {C : Control X → Control X → Prop}
    {st : Strand P}
    (straight : st.redirect = []) (held : ∀ r v, m.store.root? r = some v → ok v) {row row' : Row X}
    (along : RowAlong g ok D C row row') {t : Store} {es : List RowEvent} {c : Control X}
    (ran : execRow st.reach row m.store [] = .ok t es c) :
    ∃ c', execRow (f st).reach row' n.store [] = .ok (t.renamed g) (es.map (RowEvent.renamed g)) c' ∧ C c c' ∧
      Reading g f (m.afterRow st.id t es) (n.afterRow (f st).id (t.renamed g) (es.map (RowEvent.renamed g))) := by
  have none_ : st.reach.redirect = [] := by
    unfold Strand.reach
    split <;> exact straight
  have seen : NamedAs g ok m.store (m.store.renamed g) := Store.named R.inj h.live held
  rw [F.reach, h.store]
  have both := along.run R.map R.inj owned none_ [] seen
  obtain ⟨_, _, same⟩ := renamed_store R owned none_ along (acc' := []) seen ran
  rw [ran, List.map_nil, same] at both
  cases both with
  | ok _ _ ends =>
    exact ⟨_, same, ends, h.afterRow R (RowFormedStep.row_acts ran) st.id (f st).id es⟩

/-! ## Atomic statements -/

/-- How a strand's mode is read beside its frames. -/
structure ModeMap (md : StrandId → Mode P → Mode Q) (f : Strand P → Strand Q) : Prop where
  mode : ∀ st x, f { st with mode := x } = { f st with mode := md st.id x }
  holding : ∀ st os b, f { st with holding := os, readOnly := b } = { f st with holding := os, readOnly := b }

theorem ModeMap.holding_eq {md : StrandId → Mode P → Mode Q} (M : ModeMap md f) (st : Strand P) :
    (f st).holding = st.holding :=
  congrArg Strand.holding (M.holding st st.holding st.readOnly)

section Atomics

variable {md : StrandId → Mode P → Mode Q} {env env' : Env} {st : Strand P} {a : Frame P} {as : List (Frame P)}
  {b : Frame Q} {bs : List (Frame Q)} {xs xs' : List Access} {es es' : List Effect} {next : P} {next' : Q}

theorem Reading.atomicBegin (h : Reading g f m n) (F : StrandMap g k f) (M : ModeMap md f) {o : ObjId}
    {header header' : Atomic} (held : header'.held o = header.held o)
    (mode : md st.id (.atomic o header [] next) = .atomic o header' [] next')
    (ok : applyControl env m st a as (.atomicBegin o header next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.atomicBegin o header' next') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  simp only [applyControl] at ok ⊢
  rw [F.reach, held]
  split at ok
  · cases ok
  rename_i outside
  rw [ite_eq_right outside]
  split at ok <;> try contradiction
  rename_i m₁ first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := Reading.begins (y' := (f st).id) h first
  simp only [e₁]
  refine ⟨_, rfl, ?_⟩
  have same := h₁.setStrand F { st with mode := .atomic o header [] next }
  rw [M.mode st, mode] at same
  exact same

theorem Reading.atomicEnd (h : Reading g f m n) (F : StrandMap g k f) (M : ModeMap md f)
    (stack : k ({ a with point := next } :: as) = { b with point := next' } :: bs)
    (ok : applyControl env m st a as (.atomicEnd next) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.atomicEnd next') xs' es = .next n' es' ∧ Reading g f m' n' := by
  simp only [applyControl] at ok ⊢
  rw [M.holding_eq]
  split at ok <;> try contradiction
  rename_i m₁ ps first
  cases ok
  obtain ⟨n₁, e₁, h₁⟩ := Reading.complete (y' := (f st).id) h first
  simp only [e₁]
  refine ⟨_, rfl, ?_⟩
  have owed : (ps ++ st.pending).map (Pending.renamed g) = ps.map (Pending.renamed g) ++ (f st).pending := by
    rw [List.map_append, F.pending_eq]
  have same := h₁.setOwing (st := { st with holding := [], readOnly := false }) F stack owed
  rw [M.holding st] at same
  exact same

end Atomics

/-! ## Strands with every name changed -/

/-- The header of an atomic statement in other names. Its test is a function of
what it reads, so it is given: the one the strand's own row made there. -/
def namedHeader (g : Root → Root) (test : List Held → Test) (h : Atomic) : Atomic :=
  { h with words := h.words.map (Place.renamed g), test }

/-- A strand's mode in other names, its points read by `p`, with the test of
the atomic statement it has begun, if any. -/
def namedMode (g : Root → Root) (p : P → Q) (test : List Held → Test) : Mode P → Mode Q
  | .run => .run
  | .joining ids cells next => .joining ids cells (p next)
  | .host call dest writes next produced =>
    .host call (dest.renamed g) (writes.map (Place.renamed g)) (p next) (produced.map (Held.renamed g))
  | .atomic o header seen next =>
    .atomic o (namedHeader g test header) (seen.map fun x => (x.1.renamed g, x.2)) (p next)

/-- A strand in the names the source's statements have: its frames by `k`, and
the places of its debts, of its mode and of the binding its result goes to
renamed too. A context's own result is an owned value, which names no place. -/
def namedStrand (g : Root → Root) (p : P → Q) (tests : StrandId → List Held → Test)
    (k : List (Frame P) → List (Frame Q)) (steps : StrandId → Nat → Nat) (st : Strand P) : Strand Q where
  id := st.id
  frames := k st.frames
  mode := namedMode g p (tests st.id) st.mode
  pending := st.pending.map (Pending.renamed g)
  holding := st.holding
  readOnly := st.readOnly
  completed := st.completed
  member := st.member
  starter := st.starter
  redirect := st.redirect
  within := st.within
  withinReadOnly := st.withinReadOnly
  resultTo := st.resultTo.map (Place.renamed g)
  result := st.result
  resultRelease := st.resultRelease
  steps := steps st.id st.steps
  windows := st.windows

theorem namedStrand_map (p : P → Q) (tests : StrandId → List Held → Test) (steps : StrandId → Nat → Nat)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) :
    StrandMap g k (namedStrand g p tests k steps) where
  id _ := rfl
  reach _ := rfl
  redirect _ := rfl
  pending _ _ := rfl
  frames _ _ := rfl
  completed _ _ := rfl
  empty := empty

theorem namedStrand_modes (p : P → Q) (tests : StrandId → List Held → Test) (steps : StrandId → Nat → Nat) :
    ModeMap (fun s => namedMode g p (tests s)) (namedStrand g p tests k steps) where
  mode _ _ := rfl
  holding _ _ _ := rfl

#print axioms Reading.row
#print axioms Reading.atomicBegin
#print axioms Reading.atomicEnd

end Kernel.NamedSteps
