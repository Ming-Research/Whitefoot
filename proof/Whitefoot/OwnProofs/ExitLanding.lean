import Whitefoot.OwnProofs.ExitRoots
import Whitefoot.OwnProofs.ExitTrace

/-!
# Where a successful row leaves the references of each activation

A call or a start binds the bindings of a new activation and no other. Its
parameters select no binding of that activation, and a transfer achieves
the same bound with its prepared arguments. Other edges transport roots
through the settled pass.
-/

namespace Kernel.ExitHistory

variable {C P Ty : Type} {u v : Store} {act : ActId} {args : List (String × Held)}

/-- All references selecting a root in the later store already selected it
in the earlier one. -/
def Keeps (u v : Store) : Prop :=
  ∀ a name r, RootPoints v a name r → RootPoints u a name r

/-- The same for every activation but `act`. -/
def KeepsExcept (act : ActId) (u v : Store) : Prop :=
  ∀ a, a ≠ act → ∀ name r, RootPoints v a name r → RootPoints u a name r

theorem Keeps.plain (changes : StackOrder.Plain u v) : Keeps u v := by
  induction changes with
  | refl => exact fun _ _ _ h => h
  | put_plain _ put plain ih =>
    rintro a name r ⟨held, ts, hv, ht, sel⟩
    rcases reference_after_put put hv ht with prev | ⟨_, written⟩
    · exact ih a name r ⟨held, ts, prev, ht, sel⟩
    rw [plain held written] at ht
    cases ht
  | drop _ _ ih =>
    rintro a name r ⟨held, ts, hv, ht, sel⟩
    exact ih a name r ⟨held, ts, Store.root?_of_dropActivation hv, ht, sel⟩

private theorem fold_bind (outside : StackOrder.ArgumentsOutside act args)
    {a : ActId} {name x : String}
    (p : Points (args.foldl (fun s (n, w) => s.setRoot (.binding act n) (some w)) u) a name x) :
    Points u a name x ∧ (a = act → name ∉ args.map Prod.fst) := by
  induction args generalizing u with
  | nil => exact ⟨p, by simp⟩
  | cons z rest ih =>
    obtain ⟨⟨held, ts, get, ht, sel⟩, tail⟩ :=
      ih (fun w hw => outside w (List.mem_cons_of_mem z hw)) (u := u.setRoot (.binding act z.1) (some z.2)) p
    by_cases eq : Root.binding a name = .binding act z.1
    · obtain ⟨rfl, rfl⟩ := Root.binding.inj eq
      rw [Store.root?_setRoot_self] at get
      cases get
      obtain ⟨places, support⟩ := outside z List.mem_cons_self ts ht
      exact (Points.not_outside sel places support).elim
    rw [Store.root?_setRoot_other _ _ eq] at get
    refine ⟨⟨held, ts, get, ht, sel⟩, fun same mem => ?_⟩
    rcases List.mem_cons.mp mem with first | later
    · exact eq (by rw [same, first])
    · exact tail same later

/-- Binding the parameters of an activation changes the references of no
other activation, whatever roots they select. -/
private theorem fold_other {a : ActId} (ne : a ≠ act) {name : String} {r : Root}
    (p : RootPoints (args.foldl (fun s (n, w) => s.setRoot (.binding act n) (some w)) u) a name r) :
    RootPoints u a name r := by
  induction args generalizing u with
  | nil => exact p
  | cons z rest ih =>
    obtain ⟨held, ts, get, ht, sel⟩ :=
      ih (u := u.setRoot (.binding act z.1) (some z.2)) p
    have diff : ¬ Root.binding a name = .binding act z.1 := fun eq => ne (Root.binding.inj eq).1
    rw [Store.root?_setRoot_other _ _ diff] at get
    exact ⟨held, ts, get, ht, sel⟩

theorem Keeps.bind : KeepsExcept act u (bindArgs u act args) :=
  fun _ ne _ _ p => fold_other (u := u.beginActivation act) ne p

variable [DecidableEq Ty] {R : Realized C P Ty} {f : Frame P}

/-- Source names at the callee's entry, including the entry copies. -/
def Entry (R : Realized C P Ty) (entry : P) (args : List (String × Held)) : Prop :=
  ∃ fn, R.nodeOf entry = some (fn, 0) ∧ args.map Prod.fst = ((R.prog[fn]?).map Body.boundNames).getD []

variable [Code C P] {m : Machine P} {s : StrandId} {st : Strand P}

private theorem aligned_entry {fn : Nat} {K : Machine P → Prop} (reach : R.ReachedWith K m) (point : R.nodeOf f.point = some (fn, 0))
    (outside : ∀ b, R.prog[fn]? = some b → ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      ∀ y, ¬ Points u f.act x y) : RootAligned R u f := by
  intro g j b a pt body state
  obtain ⟨eg, ej⟩ := Prod.mk.inj (Option.some.inj (pt.symm.trans point))
  subst g j
  have ins := Realized.ins_of_stateAt body state
  obtain ⟨extra, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have ne : 0 < b.nodes.length := by
    have lt := (List.getElem?_eq_some_iff.mp ins).1
    rw [pass.run] at lt
    have sizes := Joins.recorded_first R.tc (R.pr fn) b extra _ (Nat.le_refl _)
    exact Nat.lt_of_lt_of_le lt (Nat.le_of_eq sizes.1)
  refine RootTracks.transfer (o := entryState b) ?_ (Joins.entry_transfer ne ins)
  intro h hh _ r p
  obtain ⟨t, ref, targets⟩ := SelfTransfer.entry_holder b h hh
  rw [targets]
  refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
  intro y eq
  subst eq
  exact outside b body h.name t ref y p

theorem Entry.aligned (d : Entry R f.point args) {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (outside : StackOrder.ArgumentsOutside f.act args) : RootAligned R (bindArgs u f.act args) f := by
  obtain ⟨fn, pt, names⟩ := d
  apply aligned_entry reach pt
  intro b body x t ref y p
  have mem : x ∈ b.params.map Prod.fst := List.mem_map.mpr ⟨_, ref, rfl⟩
  apply (fold_bind (u := u.beginActivation f.act) outside p).2 rfl
  rw [names, body]
  exact List.mem_append_left _ mem

/-- What the row has established at the continuation, even if that
continuation will wait for a call, a join or an atomic statement. -/
def Landing (R : Realized C P Ty) (u : Store) (f : Frame P) : Control P → Prop
  | .call entry args _ n | .start entry args _ n _ =>
    RootAligned R u {f with point := n} ∧ Entry R entry args
  | .goto n | .scopeExit _ _ n | .create _ _ _ _ n | .share _ _ n
  | .join n | .joinOne _ n | .atomicBegin _ _ n | .atomicEnd n | .input _ n | .host _ _ _ _ _ n =>
    RootAligned R u {f with point := n}
  | .ret _ | .endExecution .. => True
  | _ => False

private theorem edge (d : RowWhole C P Ty) (input : RootAligned d.R d.m.store d.f)
    (n : P) (next : (match d.R.nodeOf n with
      | some (g, k) => g == d.fn && (d.node.succ.contains k || d.node.back == some k)
      | none => false) = true) :
    RootAligned d.R d.store {d.f with point := n} := by
  intro g k b a pt hb ha
  change d.R.nodeOf n = some (g, k) at pt
  simp only [pt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at next
  obtain ⟨rfl, follows⟩ := next
  rw [d.body] at hb
  cases hb
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have out := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at out
  have post := run_tracks d (input d.fn d.j d.b d.input d.point d.body d.state)
  exact post.transfer (Joins.edge_transfer pass d.reached.1.2.1 d.body d.atNode follows out
    (Realized.ins_of_stateAt d.body ha))

private theorem ordinary (d : RowWhole C P Ty) (input : RootAligned d.R d.m.store d.f) :
    Landing d.R d.store d.f d.ctl := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  have hnd : d.context.body.nodes[d.context.node]? = some d.node := d.atNode
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [hnd, Option.map_some, Option.getD_some] at control
  have follow := edge d input
  cases ctl : d.ctl <;> rw [ctl] at control
  case goto n =>
    have matchGoto := acts.2
    rw [ctl] at matchGoto
    obtain ⟨k, target, kind⟩ := SelfTransfer.target d.atNode matchGoto
      (fun tr => by rw [d.ordinary] at tr; contradiction)
    rcases kind with ⟨_, step⟩ | ⟨tr, _⟩
    · apply follow n
      simp [target, step]
    · rw [d.ordinary] at tr
      contradiction
  case scopeExit =>
    exact follow _ (Bool.and_eq_true_iff.mp control).2
  case ret => trivial
  case call entry args dest n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact ⟨follow n last.2, _, last.1.1.1, last.1.1.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact ⟨follow n last.1.2, _, last.1.1.1, last.1.1.2⟩
    · contradiction
  case start entry args dest n walk =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact ⟨follow n last.2, _, last.1.1.1, last.1.1.2.1⟩
    · contradiction
  case create kind walk value dest n =>
    cases kind <;> try contradiction
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · exact follow _ (Bool.and_eq_true_iff.mp last).2
    · contradiction
  case endExecution => trivial
  case host name args waits dest writes n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · exact follow n (Bool.and_eq_true_iff.mp last).2
    · simp only [Bool.and_eq_true] at last
      exact follow n last.1.2
    · contradiction
  all_goals
    first
    | contradiction
    | have last := (Bool.and_eq_true_iff.mp control).2
      split at last
      · first | exact follow _ last | exact follow _ (Bool.and_eq_true_iff.mp last).2
      · contradiction

/-- A binding event belongs to the row's activation. Claims cannot
install references even at places the row does not otherwise access. -/
theorem other_row {es : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl) {a : ActId} (ne : a ≠ f.act) :
    ∀ name r, RootPoints u a name r → RootPoints m.store a name r := by
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨_, _, _, _, acts, leaves⟩ := stepRealizes_ok hz
  have recs := (stepLeaves_parts leaves).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  refine execRow_induction st.reach (Code.rowAt R.code f.point f.act) m.store u es ctl res
    (fun t _ => ∀ name r, RootPoints t a name r → RootPoints m.store a name r) (fun _ _ h => h) ?_
  intro row t acc z added next v _ step rest ih name r point
  obtain ⟨held, ts, hv, ht, sel⟩ := point
  obtain ⟨_, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have mem : ∀ e ∈ added, e ∈ es := fun e he => by
    rw [events]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  have claims k value (hm : RowEvent.access k value ∈ added) (claim : k.claim = true) :
      (value.bind Held.targets).isNone = true := by
    cases value with
    | none => rfl
    | some w => simp [StackOrder.claims_plain acts k w (mem _ hm) claim]
  rcases step.reference_origin claims hv ht with prior | record
  · exact ih name r ⟨held, ts, prior, ht, sel⟩
  rcases matchRefRecords_origin recs.2 (mem _ record) with ⟨_, _, eq, _⟩ | extra
  · exact (ne (Root.binding.inj eq).1).elim
  rcases Bool.or_eq_true_iff.mp extra with tr | atomic
  · simp [transferBindMatches, ne] at tr
  · obtain ⟨_, _, _, _, eq⟩ := atomicBindMatches_root atomic
    exact (ne (Root.binding.inj eq).1).elim

theorem row_landing {es : List RowEvent} {ctl : Control P}
    {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl) (input : RootAligned R m.store f) :
    Landing R u f ctl ∧ StackOrder.Passed m.counts f.origin ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  cases tr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    let d : RowWhole C P Ty := StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _
        store := u, events := es, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
    exact ⟨ordinary d input, StackOrder.arguments d⟩
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 body hn formed tr
    have checked := acts
    simp only [stepActs, Bool.and_eq_true] at checked
    have control := checked.2
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    cases ctl <;> try simp [single] at control
    case create kind walk value dest n => cases kind <;> simp at control
    case scopeExit => simp [Ev.goesOn, Ev.endsStep] at control
    case goto n =>
      obtain ⟨k, target, kind⟩ := SelfTransfer.target hn checked.2 (fun _ => single)
      have zero : k = 0 := kind.elim (fun h => by simp [tr] at h) And.right
      subst k
      refine ⟨?_, True.intro⟩
      change RootAligned R u {f with point := n}
      apply aligned_entry reach target
      intro b' hb x t member y p
      rw [body] at hb
      cases hb
      let d := SelfTransfer.TransferRow.ofStep R s j reach.1 (recording reach) body tr single res acts leaves
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨v, arg, bound, _, _⟩ := d.reference hk
      obtain ⟨held, ts, get, ht, sel⟩ := p
      have eq : v = held := Option.some.inj (bound.symm.trans get)
      subst held
      have roots := StackOrder.parameterRoots reach f.act b k x t hk (tempName "arg" k)
        (by simp) v ts arg ht
      rcases sel with (⟨q, hq, he⟩ | ⟨q, hq, he⟩) | ⟨q, hq, he⟩
      · exact (roots.1 q hq).2 y he
      · exact (roots.2 q (by simp [Held.support, RefSupport.places, hq])).2 y he
      · exact (roots.2 q (by simp [Held.support, RefSupport.places, hq])).2 y he

end Kernel.ExitHistory
