module

public import Whitefoot.DescribeProof.Forms.Holes

/-!
# A row whose store lacks one binding of its own (part L8, #2122)

A row that took a value out of a hidden binding runs on from a store without
it, while the store of the acts still has it: `Emptied` compares the two, and
`Past` is `Stood` with such a store. A walk of operands comes to the same value
from both (`beside_emptied`), and so the acts of a place (`past_place`) and of a
write (`past_write`, `past_displaced`) are taken as where the stores are equal.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StrandLocal

/-- The store `s` holds what `t` does but at the root `x`, where it holds the
same, or nothing where `t` holds no reference. -/
structure Emptied (x : Root) (t s : Store) : Prop where
  same : SameOn (fun r => r ≠ x) t s
  slot : (s.root? x = none ∧ ∀ w, t.root? x = some w → w.targets = none) ∨ s.root? x = t.root? x
  acts : s.acts = t.acts

/-- A place that holds something is under a root that does. -/
theorem root_some {s : Store} {p : Place} {h : Held} (got : s.get? p = some h) : (s.root? p.root).isSome = true := by
  cases none_ : s.root? p.root with
  | some _ => rfl
  | none =>
    have empty : s.get? p = none := by
      unfold Store.get?
      rw [none_]
      cases p.path <;> rfl
    rw [empty] at got
    cases got

namespace Emptied

variable {x : Root} {t s : Store}

theorem refl (x : Root) (t : Store) : Emptied x t t := ⟨.refl _, .inr rfl, rfl⟩

/-- What `s` holds at a root, `t` holds there. -/
theorem agrees (h : Emptied x t s) {r : Root} (there : (s.root? r).isSome = true) : s.root? r = t.root? r := by
  by_cases at_ : r = x
  · subst at_
    rcases h.slot with ⟨none_, _⟩ | same
    · rw [none_] at there
      cases there
    · exact same
  · exact h.same.root r at_

/-- Each reference `t` holds at a root, `s` holds there. -/
theorem held (h : Emptied x t s) {r : Root} {w : Held} (there : t.root? r = some w) (is : w.targets.isNone = false) :
    s.root? r = some w := by
  by_cases at_ : r = x
  · subst at_
    rcases h.slot with ⟨_, owned⟩ | same
    · rw [owned w there] at is
      cases is
    · exact same.trans there
  · exact (h.same.root r at_).trans there

theorem on (h : Emptied x t s) {r : Root} (there : (s.root? r).isSome = true) : SameOn (fun q => q = r) t s :=
  ⟨fun q e => by rw [e]; exact h.agrees there, fun _ _ _ => by rw [h.acts]⟩

theorem keeps (h : Emptied x t s) : KeepsComplete s t where
  kept p _ got _ := ((h.on (root_some got)).get? p.path rfl).symm.trans got
  references _ _ there is := h.held there is
  leaves p _ _ got there _ :=
    Option.some.inj ((got.symm.trans ((h.on (root_some got)).get? p.path rfl)).trans there)
  tags p _ _ got there := by
    cases (got.symm.trans ((h.on (root_some got)).get? p.path rfl)).trans there
    rfl

theorem setRoot (h : Emptied x t s) (r : Root) (w : Option Held) : Emptied x (t.setRoot r w) (s.setRoot r w) where
  same := by
    refine ⟨fun r' ne => ?_, fun c n ne => ?_⟩
    · by_cases e : r' = r
      · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
      · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
        exact h.same.root r' ne
    · rw [FrameStep.setRoot_acts, FrameStep.setRoot_acts]
      exact h.same.act c n ne
  slot := by
    by_cases e : x = r
    · rw [e]
      exact .inr (by rw [Store.root?_setRoot_self, Store.root?_setRoot_self])
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact h.slot
  acts := by rw [FrameStep.setRoot_acts, FrameStep.setRoot_acts]; exact h.acts

/-- What can be put into `s` can be put into `t`. -/
theorem put (h : Emptied x t s) {p : Place} {w : Option Held} {s' : Store} (made : s.put p w = some s') :
    ∃ t', t.put p w = some t' ∧ Emptied x t' s' := by
  rw [put_eq] at made ⊢
  have left : ∀ y, leftAt (s.root? p.root) p.path w = some y → leftAt (t.root? p.root) p.path w = some y := by
    intro y eq
    cases here : s.root? p.root with
    | some v => rw [← h.agrees (by rw [here]; rfl)]; exact eq
    | none =>
      rw [here] at eq
      cases path : p.path with
      | nil =>
        rw [path] at eq
        exact eq
      | cons i rest =>
        rw [path] at eq
        cases w <;> simp [leftAt] at eq
  cases at_ : leftAt (s.root? p.root) p.path w with
  | none =>
    rw [at_] at made
    cases made
  | some y =>
    rw [at_] at made
    cases made
    rw [left y at_]
    exact ⟨_, rfl, h.setRoot p.root y⟩

theorem placed (h : Emptied x t s) {p : Place} (there : s.placeExists p = true) : t.placeExists p = true := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    have root : ∀ u : Store, u.placeExists ⟨r, []⟩ = u.rootExists r := fun u => by simp [Store.placeExists]
    rw [root] at there ⊢
    cases r <;> simp only [Store.rootExists, ← h.acts] at there ⊢
    exact there
  | cons i rest =>
    have holds : s.holds ⟨r, []⟩ = true := by
      have all := there
      simp only [Store.placeExists, Bool.and_eq_true, List.all_eq_true, List.mem_range] at all
      exact all.1.2 0 (by simp)
    obtain ⟨v, got⟩ := Option.isSome_iff_exists.1 holds
    rw [← (h.on (root_some got)).placeExists (i :: rest) rfl]
    exact there

/-- A read or a consumption defined in `s` is defined in `t`. -/
theorem defined (h : Emptied x t s) {c : Access} {holding : List ObjId} {v : Held} (got : s.get? c.place = some v)
    (hd : c.defined s holding = true) : c.defined t holding = true := by
  have on := h.on (root_some got)
  have one : s.placeExists c.place = t.placeExists c.place := on.placeExists c.place.path rfl
  have two : s.holds c.place = t.holds c.place := on.holds c.place.path rfl
  unfold Access.defined at hd ⊢
  rw [← one, ← two]
  exact hd

theorem references (h : Emptied x t s) {σ : StateSetting} (st : State σ) (act : ActId) : KeepsReferences st act s t :=
  fun _ _ _ there is => h.held there is

end Emptied

/-! ## A walk from both stores -/

section Walk

variable {P : Type} {r : StrandReach} {α : Type} {x : Root} {k : α → Row P} {mark : α → Control P}

/-- Two rows run alike up to a value from two stores, of which the first lacks
at most the root `x`: `y` goes on from there as `k` does with the value, and `z`
ends in the control that names it. A stop of `y` for a reason of an operation's
is one of `z`. -/
def Beneath (r : StrandReach) (x : Root) (k : α → Row P) (mark : α → Control P) (y z : Row P) : Prop :=
  ∀ s t acc pre, Emptied x t s →
    (∃ why, execRow r y s acc = .stuck why ∧
      (stuckOwner why = some .operations → execRow r z t pre = .stuck why)) ∨
    ∃ s' t' events a, RowPrefix r y s (k a) s' events ∧ execRow r y s acc = execRow r (k a) s' (acc ++ events) ∧
      execRow r z t pre = .ok t' (pre ++ events) (mark a) ∧ Emptied x t' s'

theorem Beneath.here (a : α) : Beneath r x k mark (k a) (.finish (mark a)) := fun s t acc pre em =>
  .inr ⟨s, t, [], a, .entry, by rw [List.append_nil], by simp [execRow], em⟩

/-- One access of both rows, then the rest of each. -/
theorem Beneath.step {y z y' z' : Row P} {s t s1 t1 : Store} {acc pre : List RowEvent} {e : RowEvent}
    (move : RowPrefix r y s y' s1 [e]) (runs : execRow r y s acc = execRow r y' s1 (acc ++ [e]))
    (runs' : execRow r z t pre = execRow r z' t1 (pre ++ [e])) (em : Emptied x t1 s1)
    (rest : Beneath r x k mark y' z') :
    (∃ why, execRow r y s acc = .stuck why ∧
      (stuckOwner why = some .operations → execRow r z t pre = .stuck why)) ∨
    ∃ s' t' events a, RowPrefix r y s (k a) s' events ∧ execRow r y s acc = execRow r (k a) s' (acc ++ events) ∧
      execRow r z t pre = .ok t' (pre ++ events) (mark a) ∧ Emptied x t' s' := by
  rcases rest s1 t1 (acc ++ [e]) (pre ++ [e]) em with ⟨why, one, two⟩ | ⟨s2, t2, events, a, to, one, two, em⟩
  · exact .inl ⟨why, runs.trans one, fun owner => runs'.trans (two owner)⟩
  · refine .inr ⟨s2, t2, [e] ++ events, a, prefix_after move to, ?_, ?_, em⟩
    · rw [runs, one, List.append_assoc]
    · rw [runs', two, List.append_assoc]

theorem Beneath.operands : OperandRelation (Beneath r x k mark) where
  outside := fun why _ _ _ _ _ => .inl ⟨why, rfl, fun _ => rfl⟩
  read := by
    intro p g l rest s t acc pre em
    cases hd : ({ kind := .read, place := p.redirectBy r.redirect } : Access).defined s r.holding with
    | false => exact .inl ⟨_, by simp only [execRow, hd], fun owner => absurd owner read_reason⟩
    | true =>
      cases hg : s.get? (p.redirectBy r.redirect) with
      | none => exact .inl ⟨_, by simp only [execRow, hd, hg], fun owner => absurd owner read_reason⟩
      | some h =>
        have hd' := em.defined hg hd
        have hg' : t.get? (p.redirectBy r.redirect) = some h :=
          ((em.on (root_some hg)).get? (p.redirectBy r.redirect).path rfl).symm.trans hg
        exact Beneath.step (prefix_one (.read rfl hd hg)) (by simp only [execRow, hd, hg])
          (by simp only [execRow, hd', hg']) em (rest h)
  consume := by
    intro p g l m rest s t acc pre em
    cases hd : ({ kind := .consume, place := p.redirectBy r.redirect, updateTarget := m } : Access).defined s
        r.writeHolding with
    | false => exact .inl ⟨_, by simp only [execRow, hd], fun owner => absurd owner consume_reason⟩
    | true =>
      cases hg : s.get? (p.redirectBy r.redirect) with
      | none => exact .inl ⟨_, by simp only [execRow, hd, hg], fun owner => absurd owner consume_reason⟩
      | some h =>
        cases hp : s.put (p.redirectBy r.redirect) none with
        | none => exact .inl ⟨_, by simp only [execRow, hd, hg, hp], fun owner => absurd owner consume_reason⟩
        | some s1 =>
          have hd' := em.defined hg hd
          have hg' : t.get? (p.redirectBy r.redirect) = some h :=
            ((em.on (root_some hg)).get? (p.redirectBy r.redirect).path rfl).symm.trans hg
          obtain ⟨t1, hp', em⟩ := em.put hp
          exact Beneath.step (prefix_one (.consume rfl hd hg hp)) (by simp only [execRow, hd, hg, hp])
            (by simp only [execRow, hd', hg', hp']) em (rest h)

/-- What a walk comes to from the row's store, given its end from the acts'
store: the same value, with the same records, or a stop, which is the same one
where an operation owns its reason. -/
theorem beside_emptied {W : (α → Row P) → Row P} (names : ∀ a b, mark a = mark b → a = b)
    (related : Beneath r x k mark (W k) (W fun a => .finish (mark a))) {s t : Store} (em : Emptied x t s)
    {fin : WalkEnd α} (walk : Walks r t W fin) (acc : List RowEvent) :
    (∃ why, execRow r (W k) s acc = .stuck why ∧ (stuckOwner why = some .operations → fin = .stops why)) ∨
    ∃ s' t' events a, fin = .gives t' events a ∧ RowPrefix r (W k) s (k a) s' events ∧
      execRow r (W k) s acc = execRow r (k a) s' (acc ++ events) ∧ Emptied x t' s' := by
  rcases related s t acc [] em with ⟨why, one, two⟩ | ⟨s', t', events, a, to, one, two, em⟩
  · refine .inl ⟨why, one, fun owner => ?_⟩
    have two := two owner
    cases fin with
    | stops why' =>
      have walk : ∀ k acc, execRow r (W k) t acc = .stuck why' := walk
      rw [walk] at two
      cases two
      rfl
    | gives t1 events b =>
      have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k b) t1 (acc ++ events) := walk
      rw [walk] at two
      simp [execRow] at two
  · refine .inr ⟨s', t', events, a, ?_, to, one, em⟩
    cases fin with
    | stops why' =>
      have walk : ∀ k acc, execRow r (W k) t acc = .stuck why' := walk
      rw [walk] at two
      cases two
    | gives t1 more b =>
      have walk : ∀ k acc, execRow r (W k) t acc = execRow r (k b) t1 (acc ++ more) := walk
      rw [walk] at two
      simp only [execRow, RowResult.ok.injEq, List.nil_append] at two
      obtain ⟨rfl, rfl, m⟩ := two
      rw [names _ _ m]

end Walk

/-! ## Part of the way, without the binding -/

section Past

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn}
  {pt : SourcePt} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
  {acc : List RowEvent} {x : String} {s0 : Store}

variable (R src m s f st0) in
/-- The strand's row came to stand before `row` in the store `s0`, which lacks
at most the slot `x` of what the arrival after its acts holds. -/
structure Past (strand : Strand SourcePt) (x : String) (row : Row SourcePt) (acc : List RowEvent)
    (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (s0 : Store) : Prop where
  path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row s0 acc
  valid : ValidAs m s f.readAct acc (st0.applyAll done) a
  entries : EntriesValidAs m s f.readAct acc (st0.applyAll done) a
  emptied : Emptied (.binding f.readAct x) a.store s0

/-- The row's store past its slot differs from the arrival's there alone. -/
theorem Past.aside {row : Row SourcePt} (past : Past R src m s f st0 strand x row acc done a s0) :
    Beside f.readAct [x] a.store s0 :=
  ⟨fun r ne => past.emptied.same.root r (ne _ (List.mem_singleton.2 rfl)),
    fun c n ne => past.emptied.same.act c n (ne _ (List.mem_singleton.2 rfl))⟩

/-- What a row past its slot leaves for the end of its edge. -/
theorem Past.leaves {row : Row SourcePt} (past : Past R src m s f st0 strand x row acc done a s0)
    (reserved : ¬ OpenName x) (unnamed : ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ x) :
    RowLeaves m s f.readAct acc s0 (st0.applyAll done) a [] [x] [] where
  valid := by
    rw [List.append_nil]
    exact past.valid
  beside := past.aside
  apart := fun y mem => .inr (by
    rw [List.mem_singleton.1 mem]
    exact ⟨reserved, unnamed⟩)
  owned := fun _ _ mem => nomatch mem

/-- A place of the statement, found as `does_place` finds it. -/
theorem past_place (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written) {p : Tree}
    (origin : RowOrigin R src f fn rd f.point.pos written p)
    (inside : Walked fn f.point.pos written p) (place : p.prod = "place") {tag : String} {q : PlaceAt}
    {acts later : List (Act (R.setting src))} (gives : placeActs rd tag fuel p = some (acts, q))
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 (done ++ acts ++ later))
    (uses : q.paths ≠ [] → ∃ act path, path ∈ q.paths ∧ act.place? = some path ∧
      OnEdge R src f st0 (done ++ acts ++ [act]))
    {Post : Store → List RowEvent → Control SourcePt → Prop} {k : KeyedPlace → Row SourcePt}
    (past : Past R src m s f st0 strand x (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc
      done a s0)
    (rest : ∀ h b out acc s1, Along R src m prior s f st0 inputs (done ++ acts) b out →
      ActsTaken (R.setting src) (st0.applyAll done) acts a b held out →
      Past R src m s f st0 strand x (k h) acc (done ++ acts) b s1 →
      (∀ v, out v → CoversUnder (R.setting src) (st0.applyAll (done ++ acts)) b v →
        b.store.placeExists h.place = true → q.InUse (st0.applyAll (done ++ acts)) later →
          q.Reads (st0.applyAll (done ++ acts)) b v h) →
      Does strand.reach Post (R.SiteReached src) (k h) s1 acc) :
    Does strand.reach Post (R.SiteReached src) (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k)
      s0 acc := by
  obtain ⟨fin, walk, _⟩ := ends_place (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel p a.store
  obtain ⟨value, stop⟩ := walked along (DescribeProof.Formed.place_rootless gives) edge.before uses
    (row.expressions.places s f strand row.ordinary row.ready row.at_ fn row.fn_ pi.stmt rd fuel f.point.pos written row.reads fuel
      (Nat.le_refl _) p place inside origin tag acts q gives later _ a held acc
      (along.inRow (acts := acts ++ later) past.valid.validWith (by rw [← List.append_assoc]; exact edge))
      ⟨k, s0, past.path, past.emptied.keeps⟩ fin walk)
  rcases beside_emptied placeMark_names
      ((Beneath.operands.operands (R.params src) (R.source src) f.readAct rd.names fuel).2.1 p k
        (fun q => .finish (placeMark q)) fun q => Beneath.here q) past.emptied walk acc with
    ⟨why, one, two⟩ | ⟨s1, t1, events, h, rfl, to, one, em⟩
  · refine ⟨fun t' events c eq => ?_, fun why' eq owner => ?_⟩ <;> rw [one] at eq
    · cases eq
    · cases eq
      exact stop why (two owner) owner
  · obtain ⟨b, out, along', taken, store, left, says⟩ := value t1 events h rfl
    subst store
    have left : ValidOn m s f.readAct acc events (st0.applyAll done) a ((st0.applyAll done).applyAll acts) b := left
    unfold Does
    rw [one]
    exact rest h b out (acc ++ events) s1 along' taken
      ⟨prefix_after past.path to, by rw [State.applyAll_append]; exact left.2.1 past.valid,
        by rw [State.applyAll_append]; exact left.2.2 past.entries, em⟩
      (by rw [State.applyAll_append] at says ⊢; exact says)

/-- A write whose act names its place and its content, as `does_write` takes it. -/
theorem past_write (row : AtRow R src env entryStart m prior s f st0 strand fn pt pi rd fuel written)
    {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [act])) (typed : act.WritesTyped (st0.applyAll done))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (past : Past R src m s f st0 strand x (.write p h next) acc done a s0)
    (rest : ∀ b out acc s1, Along R src m prior s f st0 inputs (done ++ [act]) b out →
      Past R src m s f st0 strand x next acc (done ++ [act]) b s1 →
      Does strand.reach Post (R.SiteReached src) next s1 acc) :
    Does strand.reach Post (R.SiteReached src) (.write p h next) s0 acc := by
  have same : p.redirectBy strand.reach.redirect = p := by rw [row.plain]; rfl
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → R.SiteReached src := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .write, place := p } : Access).defined s0 strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    have exists_ : a.store.placeExists p = true := by
      simp only [Access.defined, Bool.and_eq_true] at hd
      exact past.emptied.placed hd.1.1
    cases hp : s0.put p (some h) with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | some s1 =>
      obtain ⟨t1, put, em⟩ := past.emptied.put hp
      have move : RowAdvance strand.reach (.write p h next) s0 { kind := .write, place := p }
          (RowEvent.ofWrite { kind := .write, place := p } p h) next s1 :=
        .write (by rw [same]) hd hp
      obtain ⟨b, out, taken, eqs, places, left⟩ := row.writes.takes s f strand row.ready row.at_ act (st0.applyAll done) a
        held acc (along.inRow past.valid.validWith edge) typed p (some h) t1 (written exists_)
        (fun _ => ⟨_, .inl ⟨_, _, _, _, past.path, move⟩⟩) put
      have valid := left s1 (Or.inl ⟨_, _, _, _, past.path, move⟩) (em.references _ _)
      have rest := rest b out (acc ++ RowEvent.ofWrite { kind := .write, place := p } p h) s1
        (along.step taken fun _ => places)
        ⟨.step past.path move, by rw [State.applyAll_append]; exact valid.2.1 past.valid,
          by rw [State.applyAll_append]; exact valid.2.2 past.entries, by rw [eqs]; exact em⟩
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
      · exact rest.1 t' events c eq
      · exact rest.2 why eq

theorem read_owned :
    stuckOwner "a read of a place that does not exist, holds no value or does not admit it" = some .ownership := by
  decide +kernel

variable (R src m f) in
/-- The temporary in which an assignment's row keeps the value it displaces is
no other's: the row assigns no place of it, and no reference the trace holds or
the row makes selects one, so that keeping the value there and releasing it ends
none. -/
structure Spare (strand : Strand SourcePt) : Prop where
  target : ∀ (p : Place) (h : Held) (next : Row SourcePt) t acc,
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.read p fun o => .write (Place.binding f.readAct displacedName) o (.write p h next)) t acc →
    p.root ≠ .binding f.readAct displacedName
  trace : Unreferred m.trace (.binding f.readAct displacedName)
  records : ∀ next t acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next t acc →
    RefsApart (.binding f.readAct displacedName) acc

/-- An assignment's write over a value: the row reads the value, keeps it in
the temporary and writes. The edge has only the write. -/
theorem past_displaced {origin : Option (ArrivalAt (R.setting src))} {base : State (R.setting src)}
    (row : AtRow R src env entryStart m prior s f base strand fn pt pi rd fuel written)
    {act : Act (R.setting src)} {p : Place} {h : Held} {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (edge : OnEdge R src f st0 (done ++ [act])) (typed : act.WritesTyped (st0.applyAll done))
    (written : a.store.placeExists p = true → ∀ v, held v → CoversUnder (R.setting src) (st0.applyAll done) a v →
      WrittenAt (st0.applyAll done) v a p (some h) act ∧ WriteStands (st0.applyAll done) v a act)
    (spare : Spare R src m f strand) (unnamed : ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ displacedName)
    (unnamed' : ∀ r ∈ (st0.applyAll (done ++ [act])).roots, r.1 ≠ displacedName)
    (reserved : ¬ OpenName x) (free : ∀ r ∈ (st0.applyAll (done ++ [act])).roots, r.1 ≠ x)
    (past : Past R src m s f st0 strand x
      (.read p fun o => .write (Place.binding f.readAct displacedName) o (.write p h next)) acc done a s0)
    (rest : ∀ b out t acc, AlongFrom R src m prior s f st0 inputs origin (done ++ [act]) b out →
      (∀ walk, RowLeaves m s f.readAct acc t (st0.applyAll (done ++ [act])) b [] [displacedName, x]
        (owedConsumes strand.reach [] [(Place.binding f.readAct displacedName, walk)])) →
      Does strand.reach Post (RowSite R src origin) next t acc) :
    Does strand.reach Post (RowSite R src origin)
      (.read p fun o => .write (Place.binding f.readAct displacedName) o (.write p h next)) s0 acc := by
  have same : ∀ q : Place, q.redirectBy strand.reach.redirect = q := fun q => by rw [row.plain]; rfl
  have unread : ∀ why, "a read of a place that does not exist, holds no value or does not admit it" = why →
      stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, read_owned] at owner
    cases owner
  have unwritten : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → RowSite R src origin := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .read, place := p } : Access).defined s0 strand.reach.holding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unread why (RowResult.stuck.inj eq)
  | true =>
    have exists_ : a.store.placeExists p = true := by
      simp only [Access.defined, Bool.and_eq_true] at hd
      exact past.emptied.placed hd.1.1
    cases hg : s0.get? p with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg] at eq
      · cases eq
      · exact unread why (RowResult.stuck.inj eq)
    | some o =>
      have apart : (Place.binding f.readAct displacedName).root ≠ p.root :=
        Ne.symm (spare.target _ _ _ _ _ past.path)
      obtain ⟨t1, hp1⟩ : ∃ t1, s0.put (Place.binding f.readAct displacedName) (some o) = some t1 := ⟨_, rfl⟩
      cases hd1 : ({ kind := .write, place := Place.binding f.readAct displacedName } : Access).defined s0
          strand.reach.writeHolding with
      | false =>
        refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hg, hd1] at eq
        · cases eq
        · exact unwritten why (RowResult.stuck.inj eq)
      | true =>
        cases hd2 : ({ kind := .write, place := p } : Access).defined t1 strand.reach.writeHolding with
        | false =>
          refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
            simp only [execRow, same, hd, hg, hd1, hp1, hd2] at eq
          · cases eq
          · exact unwritten why (RowResult.stuck.inj eq)
        | true =>
          cases hp2 : t1.put p (some h) with
          | none =>
            refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
              simp only [execRow, same, hd, hg, hd1, hp1, hd2, hp2] at eq
            · cases eq
            · exact unwritten why (RowResult.stuck.inj eq)
          | some t2 =>
            obtain ⟨u1, u2, one, two, alike⟩ := put_comm (p := Place.binding f.readAct displacedName) (q := p) apart hp1 hp2
            obtain ⟨v1, one', emptied⟩ := past.emptied.put one
            have path := (past.path.step
              (.read (a := { kind := .read, place := p }) (by rw [same]) hd hg)).step
              (.write (a := { kind := .write, place := Place.binding f.readAct displacedName }) (by rw [same]) hd1 hp1)
            have move : RowAdvance strand.reach (.write p h next) t1 { kind := .write, place := p }
                (RowEvent.ofWrite { kind := .write, place := p } p h) next t2 :=
              .write (by rw [same]) hd2 hp2
            have binds := spare.records _ _ _ path
            have kept : ValidAs m s f.readAct (acc ++ [.access { kind := .read, place := p } none] ++
                RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct displacedName }
                  (Place.binding f.readAct displacedName) o) (st0.applyAll done) a := by
              intro r mem
              rw [past.valid r mem, List.append_assoc]
              rw [List.append_assoc] at binds
              refine (valid_records_apart _ (fun ev mem' => ?_) (unreferred_emit spare.trace (spare.records _ _ _ past.path))
                fun q ts b mem' => binds q ts b (List.mem_append_right _ mem')).symm
              rcases List.mem_append.1 mem' with mem' | mem'
              · rw [List.mem_singleton.1 mem']
                exact .inl rfl
              · rcases ofWrite_mem mem' with rfl | ⟨ts, rfl⟩
                · exact .inr rfl
                · exact fun same => unnamed r mem (Root.binding.inj same).2.symm
            obtain ⟨b, out, taken, eqs, places, left⟩ := row.writes.takes s f strand row.ready row.at_ act
              (st0.applyAll done) a held _ (along.inRow kept.validWith edge) typed p (some h) v1 (written exists_)
              (fun _ => ⟨_, .inl ⟨_, _, _, _, path, move⟩⟩) one'
            have two : some (u1.setRoot (.binding f.readAct displacedName) (some o)) = some u2 := two
            cases two
            have root : ∀ r, r ≠ .binding f.readAct displacedName → t2.root? r = u1.root? r := fun r ne =>
              (alike.root r trivial).symm.trans (Store.root?_setRoot_other _ _ ne)
            have beside : StrandLocal.SameOn (fun r => r ≠ .binding f.readAct displacedName ∧ r ≠ .binding f.readAct x)
                b.store t2 := by
              rw [eqs]
              refine ⟨fun r ne => (root r ne.1).trans (emptied.same.root r ne.2), fun c n _ => ?_⟩
              have same : c ∈ t2.acts ↔ c ∈ u1.acts := (alike.act c n trivial).symm
              rw [emptied.acts] at same
              exact same
            have after : (st0.applyAll done).perform act = st0.applyAll (done ++ [act]) := by
              rw [State.applyAll_append]
              rfl
            rw [after] at left
            have valid := left t2 (Or.inl ⟨_, _, _, _, path, move⟩) (by
              intro r mem h' there refers
              have e := root (.binding f.readAct r.1) fun same => unnamed' r mem (Root.binding.inj same).2
              exact e.trans (emptied.held there refers))
            have valid := valid.2.1 kept
            have far := unreferred_emit (s := s) spare.trace (spare.records _ _ _ (path.step move))
            have rest := rest b out t2 _ (along.step taken fun _ => places) fun walk => by
              rw [owed_one row.plain]
              exact {
              valid := fun r mem => (valid r mem).trans (valid_records_apart _ (fun ev mem' => (by
                rw [List.mem_singleton.1 mem']
                exact .inr rfl)) far (fun q ts b mem' => by
                  cases List.mem_singleton.1 mem')).symm
              beside := by
                show Beside f.readAct [displacedName, x] b.store (t2.setRoot (.binding f.readAct displacedName) none)
                have off : ∀ r, (∀ y ∈ [displacedName, x], r ≠ Root.binding f.readAct y) →
                    r ≠ .binding f.readAct displacedName ∧ r ≠ .binding f.readAct x := fun r ne =>
                  ⟨ne _ List.mem_cons_self, ne _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
                exact ⟨fun r ne => (Store.root?_setRoot_other _ _ (off r ne).1).trans (beside.root r (off r ne)),
                  fun c n ne => beside.act c n (off _ ne)⟩
              apart := fun y mem => .inr (by
                rcases List.mem_cons.1 mem with rfl | mem
                · exact ⟨displaced_reserved, unnamed'⟩
                · rw [List.mem_singleton.1 mem]
                  exact ⟨reserved, free⟩)
              owned := fun _ _ mem => nomatch mem }
            refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;>
              simp only [execRow, same, hd, hg, hd1, hp1, hd2, hp2] at eq
            · exact rest.1 t' events c eq
            · exact rest.2 why eq

end Past

end FormsProof

end Kernel
