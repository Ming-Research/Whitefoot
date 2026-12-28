import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.ClauseReads.RootsBefore
import Whitefoot.DescribeProof.ClauseReads.RootsExit
import Whitefoot.DescribeProof.ClauseReads.RootsLeft
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.StateProof.ExitView

/-!
# A read judged after the node an edge comes from (part L8, #2028)

Of a relation listed after the events of the node an edge comes from
(`ReadAfter`), chapter 7 judged each read in the state those events leave, or in
the state before the scopes they end last. The moment the way agrees with has
what the judgment says (`after_stands`):

- after a row that ends scopes, by what the row left and what its strand owes
  (`stands_left`);
- after a row that goes on otherwise, at the first machine at which the strand
  runs in the activation again (`left_first`);
- after a row that joins the contexts it started, at the machine right after it,
  since what the strand can read is the same when it runs again
  (`joined_since`);
- after a row that makes a call, at the machine the call returned to, which is
  the premise `CallsKeepReads`, which `callsKeepReads` proves.
-/

namespace Kernel
namespace DescribeProof.RootsLive

open ReadyArrivalsProof RowBoundary

/-! ## The scopes a node ends -/

section Judged

variable {P Ty : Type} [DecidableEq Ty]

/-- The bindings that leave scope at a node whose last event ends `scopes`. -/
theorem exit_ends (c : Ctx Ty) (scopes : List (List String)) : ∀ (pre : List (Ev Ty)) (k : Nat) (a : AState Ty),
    (nodeReleasesFrom c k a (pre ++ [.scopeExit scopes])).2 = scopes.flatten
  | [], _, _ => by simp only [List.nil_append, nodeReleasesFrom]
  | e :: pre, k, a => by
    have rest := exit_ends c scopes pre (k + 1) (evStep c a e).1
    obtain ⟨e', es, eq⟩ : ∃ e' es, pre ++ [Ev.scopeExit scopes] = e' :: es := by
      cases pre with
      | nil => exact ⟨_, _, rfl⟩
      | cons x xs => exact ⟨_, _, rfl⟩
    rw [eq] at rest
    rw [List.cons_append, eq]
    cases e <;> simp only [nodeReleasesFrom] <;> exact rest

/-- A formed node ends scopes by its last event alone, and no event before it
ends the step. -/
theorem exit_alone {c : Ctx Ty} {a : AState Ty} {evs : List (Ev Ty)} (formed : nodeFormed c a evs = true) {k : Nat}
    {scopes : List (List String)} (at' : evs[k]? = some (.scopeExit scopes)) :
    evs = evs.take k ++ [.scopeExit scopes] ∧ ∀ e ∈ evs.take k, e.endsStep = false := by
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have quiet : ∀ e ∈ evs.dropLast, e.endsStep = false := by
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at formed
    intro e he
    simpa using formed.1.1.1.1.1.1.1.1.1.1 e he
  have last : k + 1 = evs.length := by
    apply Classical.byContradiction
    intro more
    have mem : Ev.scopeExit scopes ∈ evs.dropLast := by
      refine List.mem_of_getElem? (i := k) ?_
      rw [List.getElem?_dropLast, ite_eq_left (by omega)]
      exact at'
    have := quiet _ mem
    simp [Ev.endsStep] at this
  have split : evs = evs.take k ++ [.scopeExit scopes] := by
    have whole := (List.take_append_drop k evs).symm
    rw [List.drop_eq_getElem_cons lt, List.drop_eq_nil_of_le (by omega),
      Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at')] at whole
    exact whole
  refine ⟨split, fun e he => quiet e ?_⟩
  rw [split, List.dropLast_concat]
  exact he

variable {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Valuation}
  {a : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId}

/-- The bindings a scope exit of a row names are those its node ends. -/
theorem exit_names {gone : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (control : controlMatches c fn prog nodeOf val a evs store act (.scopeExit gone rel next) = true) :
    gone = (nodeReleases c a evs).2 := by
  unfold controlMatches at control
  generalize nodeReleases c a evs = pair at control ⊢
  obtain ⟨rels, ends⟩ := pair
  simp only [Bool.and_eq_true, beq_iff_eq] at control
  exact control.1.1

/-- A row of a node that ends scopes, with another control than a scope exit,
goes on and ends no binding. -/
theorem exit_goes {pre : List (Ev Ty)} {scopes : List (List String)} (split : evs = pre ++ [.scopeExit scopes])
    {ctl : Control P} (control : controlMatches c fn prog nodeOf val a evs store act ctl = true)
    (exits : ∀ gone rel n, ctl ≠ .scopeExit gone rel n) (tails : ∀ entry args rel, ctl ≠ .tail entry args rel) :
    scopes.flatten = [] := by
  have last : evs.getLast? = some (.scopeExit scopes) := by
    rw [split]
    simp
  have ends : (nodeReleases c a evs).2 = scopes.flatten := by
    rw [split]
    exact exit_ends c scopes pre 0 a
  unfold controlMatches at control
  generalize nodeReleases c a evs = pair at control ends
  obtain ⟨rels, es⟩ := pair
  dsimp only at ends
  subst ends
  cases ctl
  case goto n =>
    simp only [last, Bool.and_eq_true, List.isEmpty_iff] at control
    exact control.2.1.2
  case scopeExit => exact absurd rfl (exits _ _ _)
  case tail => exact absurd rfl (tails _ _ _)
  case create kind _ _ _ _ => cases kind <;> simp [last] at control
  all_goals simp [last] at control

/-- The end of no binding ends no reference. -/
theorem ended_none (c : Ctx Ty) (g : Holder Ty) : g.endedBy c (.scopeEnd []) = false := by
  simp [Holder.endedBy, invalidates]

/-- What a relation may read before scopes without bindings end, it may read
after them. -/
theorem usable_exit_empty {b : Body Ty} {scopes : List (List String)} (none_ : scopes.flatten = []) {x : String}
    (h : Usable b a x) : Usable b (evStep c a (.scopeExit scopes)).1 x := by
  rcases h with ⟨own, live⟩ | ⟨ref, g, mem, name, valid⟩
  · exact .inl ⟨own, List.mem_filter.mpr ⟨live, by simp [none_]⟩⟩
  · refine .inr ⟨ref, g, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g, mem, ?_⟩, by simp [none_]⟩, name, valid⟩
    simp only [none_, ended_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- A read judged after a node's events, or before the scopes they end last, is
of a binding usable after all of them, where the row ends no binding. -/
theorem usable_out {b : Body Ty} {r : ClauseRead Ty} {x : String} (judged : Usable b (clauseState c a evs r) x)
    (listed : r.after = evs.length ∨ ∃ scopes, evs = evs.take r.after ++ [.scopeExit scopes] ∧ scopes.flatten = []) :
    Usable b (evs.foldl (fun s e => (evStep c s e).1) a) x := by
  have before := usable_before judged
  rcases listed with all | ⟨scopes, split, none_⟩
  · rw [all, List.take_length] at before
    exact before
  · rw [split, List.foldl_append]
    exact usable_exit_empty none_ before

end Judged

/-! ## The view of the moment -/

section View

variable {σ : StateSetting}

/-- The bindings that have ended for a state are those of `ends` it has no
root of. -/
theorem ended_mem {st : State σ} {act : ActId} {ends : List Root} {y : String} :
    Root.binding act y ∈ endedIn st act ends ↔ Root.binding act y ∈ ends ∧ st.rootVer y = none := by
  unfold endedIn
  rw [List.mem_filter]
  constructor
  · rintro ⟨mem, all⟩
    refine ⟨mem, ?_⟩
    cases at' : st.rootVer y with
    | none => rfl
    | some v =>
      have here := List.all_eq_true.mp all _ (StateProof.mem_of_lookup _ at')
      simp at here
  · rintro ⟨mem, none_⟩
    refine ⟨mem, List.all_eq_true.mpr fun x hx => bne_iff_ne.mpr fun eq => ?_⟩
    have some_ : (st.roots.lookup x.1).isSome = true := ExitProof.lookup_isSome_of_mem (b := x.2) hx
    rw [← (Root.binding.inj eq).2, show st.roots.lookup y = none from none_] at some_
    cases some_

/-- Emptying places leaves a root empty or alike. -/
theorem emptied_or (r : Root) : ∀ (ps : List Place) (s : Store),
    (s.emptied ps).root? r = none ∨ RootAlike (s.root? r) ((s.emptied ps).root? r)
  | [], _ => .inr (.inl rfl)
  | p :: ps, s => by
    have rest := emptied_or r ps ((s.put p none).getD s)
    show ((((s.put p none).getD s).emptied ps).root? r = none) ∨
      RootAlike (s.root? r) ((((s.put p none).getD s).emptied ps).root? r)
    cases put : s.put p none with
    | none =>
      rw [put] at rest
      exact rest
    | some s' =>
      rw [put] at rest
      rcases put_alike put r with ⟨_, none_⟩ | alike
      · refine .inl (rest.elim id fun here => ?_)
        have here : RootAlike (s'.root? r) _ := here
        rw [none_] at here
        exact here.empty
      · exact rest.imp_right alike.trans

theorem emptied_counted {r : Root} {ps : List Place} {s : Store} (counted : ∀ h, s.root? r = some h → h.counted)
    {h : Held} (there : (s.emptied ps).root? r = some h) : h.counted := by
  rcases emptied_or r ps s with none_ | same | ⟨_, v, now⟩
  · rw [there] at none_
    cases none_
  · exact counted h (same.trans there)
  · obtain rfl := Option.some.inj (there.symm.trans now)
    exact True.intro

variable {Ty : Type}

/-- The end of no scope leaves what stands. -/
theorem stands_push {s : Store} {t : Array Event} {b : Body Ty} {act : ActId} {x : String} (st : State σ)
    (h : Stands s t b act x) : Stands s (t.push ⟨[], .scopeEnd (endedIn st act []), [], false⟩) b act x := by
  rcases h with own | ⟨ref, held, ts, root, targets, valid⟩
  · exact .inl own
  · refine .inr ⟨ref, held, ts, root, targets, ?_⟩
    obtain ⟨i, ts', base, last⟩ := ConsumeKeeps.lastBind_of_valid valid
    have silent : OtherSteps.Unbinding (⟨[], .scopeEnd (endedIn st act []), [], false⟩ : Event) := fun _ _ _ kind => by
      cases kind
    exact Creation.valid_push last valid _ (OtherSteps.last_unbinding silent) (spares_none rfl)
      (Creation.completes_none fun _ kind => by cases kind)

end View

/-! ## The row the way leaves by -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- An activation left by one row last. -/
theorem row_same {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId} {n n' : Machine SourcePt}
    {earlier earlier' : List (Machine SourcePt)} {g g' : Frame SourcePt} {strand strand' : Strand SourcePt}
    {store store' : Store} {events events' : List RowEvent} {c c' : Control SourcePt}
    (h : CallRow R src prior s act n earlier g strand store events c)
    (h' : CallRow R src prior s act n' earlier' g' strand' store' events' c') :
    n = n' ∧ earlier = earlier' ∧ g = g' ∧ strand = strand' ∧ store = store' ∧ events = events' ∧ c = c' := by
  have size : earlier.length = earlier'.length := by
    rcases Nat.lt_trichotomy earlier.length earlier'.length with lt | eq | lt
    · exact absurd h'.ready (h.last n' earlier' h'.before lt g' h'.own)
    · exact eq
    · exact absurd h.ready (h'.last n earlier h.before lt g h.own)
  have whole : n :: earlier = n' :: earlier' :=
    (List.suffix_of_suffix_length_le h.before h'.before (by simp [size])).eq_of_length (by simp [size])
  obtain ⟨rfl, rfl⟩ := List.cons.inj whole
  obtain rfl := ready_frame h.ready h'.ready
  obtain rfl := Option.some.inj (h.running.symm.trans h'.running)
  have row := h.row.symm.trans h'.row
  injection row with store events c
  exact ⟨rfl, rfl, rfl, rfl, store, events, c⟩

/-- What chapter 7 judged a read by after the events of the node a row executed,
at the moment the way from that row agrees with, the bindings of `ends` that the
state `S` has no more ended: the binding is declared as the read takes it, and
stands. `S` keeps the roots where the relation is read (`here`). -/
theorem after_stands (covered : StepStaysCovered) (calls : CallsKeepReads) {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {t : MomentView}
    {ends : List Root} (moment : R.Moment src m prior s f t ends) {n : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s f.readAct n earlier g strand store events c) (S : State (R.setting src))
    {here : String → Prop} (kept : ∀ y, here y → (S.rootVer y).isSome = true) {p : RPlace R.BodyTy} {mode : BindMode}
    {x : String} (listed : ReadAfter (R.bodies src) (w.nodeOf g.point) here
      (RootAt (R.stateAt src) (SPt.of f.point, [])) p (some mode)) (root : p.root = .binding x) :
    ∃ b : Body R.BodyTy, ((b.decl? x).map (·.2) = some mode ∧ p.steps = (if mode = .ref then [.deref] else []) ∧
        referentBinding x = none) ∧
      Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn S f.readAct ends), [], false⟩) b f.readAct x ∧
      ∀ held, t.store.root? (.binding f.readAct x) = some held → held.counted := by
  have ex := so.execution
  obtain ⟨i, j, b, node, r, point, body, nodeAt, mem, rfl, declared, listed⟩ := listed
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).run.Reached n ∧ (w.realized src env start received).run.AgreedRun n := fun n reach =>
        Others.owned_reached h free reach
  have sub0 : (n :: earlier) <:+ (m :: prior) := row.before.trans (List.suffix_cons _ _)
  have reach := newest_reached (execution_suffix (m :: prior) n earlier ex sub0)
  obtain ⟨owned, run⟩ := good n reach
  have own : g.act = f.readAct := (Others.read_ready h free reach row.ready).symm.trans row.own
  obtain ⟨live, strand', found, active, pend, runs, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : (w.realized src env start received).run.Running n s strand g := ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, live, found, pend, runs, callers, frames⟩
  have res : (w.realized src env start received).result n strand g = .ok store events c := row.row
  obtain ⟨fn, k, b', node', a, out, at'⟩ := SharesKept.at_of owned running res
  have same : some (i, j) = some (fn, k) := point.symm.trans at'.point
  cases same
  obtain rfl : b = b' := Option.some.inj (body.symm.trans at'.body)
  obtain rfl : node = node' := Option.some.inj (nodeAt.symm.trans at'.atNode)
  have at_ : nodeAt? (R.cells src) (R.bodies src) (R.answers src) i j =
      some (ctxAt (R.cells src) (R.answers src i) b j, a, node) := by
    have ins := Realized.ins_of_stateAt (R := w.realized src env start received) at'.body at'.state
    change (analyzeBody (R.cells src) (R.answers src i) b).pass.ins[j]? = some (some a) at ins
    simp [nodeAt?, body, ins, nodeAt, ctxAt]
  have judged : Usable b (clauseState (ctxAt (R.cells src) (R.answers src i) b j) a node.evs r) x :=
    usable_of_clean (clause_not_rejected h.accepts.ownership at_ mem) root declared
  refine ⟨b, declared mode rfl x root, ?_⟩
  by_cases exits : ∃ names rel next, c = .scopeExit names rel next
  · -- The row ends scopes, or leaves releases.
    obtain ⟨names, rel, next, rfl⟩ := exits
    obtain ⟨rfl, rfl⟩ : ends = names.map (Root.binding f.readAct) ∧
        t = R.leftView src n s f strand.reach store events ends rel := by
      rcases moment with ⟨none_, _⟩ | ⟨n2, e2, g2, strand2, store2, events2, c2, row2, what⟩
      · exact absurd row.ready (none_ n earlier row.before g row.own)
      · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := row_same row row2
        exact what
    have named := exit_names at'.control
    obtain ⟨pre, scopes, split, namesAre, parts, usable⟩ : ∃ (pre : List (Ev R.BodyTy)) (scopes : List (List String)),
        (node.evs = pre ++ [.scopeExit scopes] ∨ (node.evs = pre ∧ scopes = [])) ∧ names = scopes.flatten ∧
        (∀ y ∈ scopes.flatten, ¬ RootAt (R.stateAt src) (SPt.of f.point, []) y) ∧
        ((b.isOwn x = true ∧
            x ∈ (pre.foldl (fun s e => (evStep (ctxAt (R.cells src) (R.answers src i) b j) s e).1) a).live) ∨
          (b.isRef x = true ∧
            ∃ q ∈ (pre.foldl (fun s e => (evStep (ctxAt (R.cells src) (R.answers src i) b j) s e).1) a).holders,
              q.name = x ∧ q.invalid = none ∧ ∀ y ∈ scopes.flatten, S.rootVer y = none → Misses q y)) := by
      have apart := usable_apart judged
      rcases listed with ⟨none_, all, _⟩ | ⟨scopes, exit_, stay, gone⟩
      · refine ⟨node.evs, [], .inr ⟨rfl, rfl⟩, ?_, fun y hy => (by cases hy), ?_⟩
        · rw [named]
          refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
          obtain ⟨pre, scopes, eq, _⟩ := ReleaseOwners.exit_last _ _ _ _ _ hy
          exact none_ scopes (by rw [eq]; simp)
        · rw [all, List.take_length] at apart
          exact apart.imp_right fun ⟨ref, q, mem, name, valid, _⟩ =>
            ⟨ref, q, mem, name, valid, fun y hy => by cases hy⟩
      · obtain ⟨split, _⟩ := exit_alone at'.formed exit_
        refine ⟨node.evs.take r.after, scopes, .inl split, ?_, fun y hy => ?_, ?_⟩
        · rw [named, split]
          exact exit_ends _ scopes _ 0 a
        · obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
          exact gone xs hxs y hy
        · refine apart.imp_right fun ⟨ref, q, mem, name, valid, misses⟩ => ⟨ref, q, mem, name, valid, fun y hy none_ => ?_⟩
          refine misses scopes exit_ y ?_
          obtain ⟨xs, hxs, hy⟩ := List.mem_flatten.mp hy
          rw [← List.take_append_drop r.left scopes] at hxs
          rcases List.mem_append.mp hxs with first | later
          · exact List.mem_flatten.mpr ⟨xs, first, hy⟩
          · have some_ := kept y (stay xs later y hy)
            rw [none_] at some_
            cases some_
    have key : Stands
        (store.emptied ((RowEvent.accesses (owedConsumes strand.reach ((R.stateAt src (SPt.of f.point)).elim
          (names.map (Root.binding f.readAct)) (endedIn · f.readAct (names.map (Root.binding f.readAct)))) rel)).map
            (·.place)))
        ((n.afterRow s store (events ++ owedConsumes strand.reach ((R.stateAt src (SPt.of f.point)).elim
          (names.map (Root.binding f.readAct)) (endedIn · f.readAct (names.map (Root.binding f.readAct)))) rel)).trace.push
            ⟨[], .scopeEnd (endedIn S f.readAct (names.map (Root.binding f.readAct))), [], false⟩) b g.act x := by
      refine stands_left (SharesKept.contextOf owned run running frames res at') rfl split (fun y hy => ?_)
        (fun e he => ?_) ?_
      · show Root.binding g.act y ∈ _
        rw [own]
        have among : Root.binding f.readAct y ∈ names.map (Root.binding f.readAct) := by
          rw [namesAre]
          exact List.mem_map_of_mem hy
        cases state : R.stateAt src (SPt.of f.point) with
        | none => exact among
        | some st =>
          refine ended_mem.mpr ⟨among, ?_⟩
          cases at'' : st.rootVer y with
          | none => rfl
          | some v => exact absurd ⟨st, state, by rw [show st.applyAll [] = st from rfl, at'']; rfl⟩ (parts y hy)
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
        exact ⟨y, congrArg (Root.binding · y) own.symm⟩
      · refine usable.imp_right fun ⟨ref, q, mem, name, valid, misses⟩ => ⟨ref, q, mem, name, valid, fun y hy => ?_⟩
        have hy : Root.binding g.act y ∈ endedIn S f.readAct (names.map (Root.binding f.readAct)) := hy
        rw [own] at hy
        obtain ⟨among, none_⟩ := ended_mem.mp hy
        obtain ⟨z, hz, eq⟩ := List.mem_map.mp among
        obtain rfl := (Root.binding.inj eq).2
        exact misses z (by rw [← namesAre]; exact hz) none_
    rw [own] at key
    refine ⟨key, fun held there => ?_⟩
    obtain ⟨n1, sub, mine, _, _⟩ := left_by h free ex ready arrives row
    obtain ⟨_, _, _, _, _, _, stored, _⟩ := exit_step (ExitHistory.recording owned) row.ready row.running row.row mine
    refine emptied_counted (fun held' there' => ?_) there
    rw [← stored] at there'
    exact h.ownership.counted free n1 (newest_reached (execution_suffix (m :: prior) n1 (n :: earlier) ex sub))
      (Place.binding f.readAct x) held' there'
  · -- The strand goes on in the activation at a later machine.
    have exits : ∀ gone rel next, c ≠ .scopeExit gone rel next := fun gone rel next eq => exits ⟨gone, rel, next, eq⟩
    obtain ⟨n1, sub1, mine, live1, changed⟩ := left_by h free ex ready arrives row
    obtain ⟨rfl, y, later, sub, after, actsy, firsty, back⟩ : ends = [] ∧ ∃ y later, (y :: later) <:+ (m :: prior) ∧
        earlier.length < later.length ∧ Acts y s g.act ∧
        (∀ n' rest, (n' :: rest) <:+ later → earlier.length < rest.length → ¬ Acts n' s g.act) ∧
        (Stands y.store y.trace b g.act x → Stands t.store t.trace b g.act x) ∧
        ∀ held, t.store.root? (.binding f.readAct x) = some held → held.counted := by
      rcases moment with ⟨none_, _⟩ | ⟨n2, e2, g2, strand2, store2, events2, c2, row2, what⟩
      · exact absurd row.ready (none_ n earlier row.before g row.own)
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := row_same row row2
      by_cases joins : ∃ next, c = .join next
      · -- The strand waits for the contexts it started, from the machine after the row.
        obtain ⟨next, rfl⟩ := joins
        obtain ⟨rfl, n1', sub', rfl⟩ := what
        have here : g.act.1 = s := ready_own h free reach row.ready
        obtain ⟨_, _, _, _, _, at_, same, new, trace, apart⟩ := joined_since h free ex ready arrives row sub'
        refine ⟨rfl, m, prior, List.suffix_refl _, ?_, ?_, ?_, fun stood => ?_, fun held there => ?_⟩
        · have := row.before.length_le
          simp only [List.length_cons] at this
          omega
        · obtain ⟨_, st, found', _, _, run', callers', frames'⟩ := id ready
          exact ⟨st, f, callers', found', run', frames',
            ((Others.read_ready h free (newest_reached ex) ready).symm.trans own.symm)⟩
        · rintro n' rest later size ⟨st', g'', callers'', found'', mode'', _, _⟩
          have within : (n' :: rest) <:+ (m :: prior) := later.trans (List.suffix_cons _ _)
          have past : (n1' :: n :: earlier) <:+ (n' :: rest) :=
            List.suffix_of_suffix_length_le sub' within (by simp only [List.length_cons]; omega)
          obtain ⟨_, z, _, foundz, _, which, _⟩ := joined_between h free ex ready arrives row sub' within past
          obtain rfl := Option.some.inj (found''.symm.trans foundz)
          rcases which with no | there
          · exact no mode''
          · exact row.last n' rest later size _ ((Others.read_ready h free
              (newest_reached (execution_suffix (m :: prior) n' rest ex within)) there).trans own) there
        · rcases stood with own_ | ⟨ref, held, ts, root, targets, valid⟩
          · refine .inl ?_
            obtain ⟨isOwn, w, there⟩ := own_
            exact ⟨isOwn, w, (same.root (.binding g.act x) here).symm.trans there⟩
          · refine .inr ⟨ref, held, ts, (same.root (.binding g.act x) here).symm.trans root, targets, ?_⟩
            rw [trace] at valid
            exact (valid_since new n1'.trace (fun e he q ts' base kind eq =>
              (apart e he).1 q ts' base kind (by rw [eq]; exact here)) valid).1
        · exact h.ownership.counted free n1' (newest_reached (execution_suffix (m :: prior) n1' (n :: earlier) ex sub'))
            (Place.binding f.readAct x) held there
      · obtain ⟨rfl, y, later, sub, after, ⟨st, g', callers', found', mode', frames', read⟩, first, rfl⟩ :
            ends = [] ∧ ∃ n' later, (n' :: later) <:+ (m :: prior) ∧ earlier.length < later.length ∧
              Reader.RunsIn n' s f.readAct ∧
              (∀ x between, (x :: between) <:+ (m :: prior) → earlier.length < between.length →
                between.length < later.length → ¬ Reader.RunsIn x s f.readAct) ∧ t = n'.view := by
          split at what
          · exact absurd rfl (exits _ _ _)
          · exact absurd ⟨_, rfl⟩ joins
          · exact what
        have reachy := newest_reached (execution_suffix (m :: prior) y later ex sub)
        refine ⟨rfl, y, later, sub, after, ⟨st, g', callers', found', mode', frames', ?_⟩, ?_, id, fun held there =>
          h.ownership.counted free y reachy (Place.binding f.readAct x) held there⟩
        · rw [← Others.read_own h free reachy found' (by rw [frames']; exact List.mem_cons_self), read, own]
        · rintro n' rest sub' size ⟨st', g'', callers'', found'', mode'', frames'', eq⟩
          have sub'' : (n' :: rest) <:+ (m :: prior) := sub'.trans ((List.suffix_cons _ _).trans sub)
          have reach' := newest_reached (execution_suffix (m :: prior) n' rest ex sub'')
          refine first n' rest sub'' size (by have := sub'.length_le; simp only [List.length_cons] at this; omega)
            ⟨st', g'', callers'', found'', mode'', frames'', ?_⟩
          rw [Others.read_own h free reach' found'' (by rw [frames'']; exact List.mem_cons_self), eq, own]
    obtain ⟨back, counted⟩ := back
    have exy := execution_suffix (m :: prior) y later ex sub
    have livey : y.ended = none := runs_before ex ready.1 sub
    have between : (n1 :: n :: earlier) <:+ (y :: later) :=
      List.suffix_of_suffix_length_le sub1 sub (by simp only [List.length_cons]; omega)
    have reachy := newest_reached exy
    -- After a self-tail transfer the strand runs in the activation no more.
    have tails : ∀ entry args rel, c ≠ .tail entry args rel := by
      rintro entry args rel rfl
      have from_ := step_from (R := w.realized src env start received) good reach found mine
      have numbered : FrameStep.Allocated n1 g.act := by
        refine allocated_step (R := w.realized src env start received) (from_ := .strand s) reach mine
          ((FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))).acts _ ?_)
        exact frameActivationsExist _ _ (R.started src start received) env n s strand reach found g
          (by rw [frames]; exact List.mem_cons_self)
      exact Retired.apart (R := w.realized src env start received) (good y reachy).1 reachy
        (Retired.since (R := w.realized src env start received) good
          (.inr ⟨numbered, .inr (LeftNode.row_tails from_ pend runs frames res)⟩) later y exy between livey) actsy
    have usable : Usable b out x := by
      rw [at'.output, Joins.passEvents_fst]
      refine usable_out judged ?_
      rcases listed with ⟨_, all, _⟩ | ⟨scopes, exit_, _⟩
      · exact .inl all
      · obtain ⟨split, _⟩ := exit_alone at'.formed exit_
        exact .inr ⟨scopes, split, exit_goes split at'.control exits tails⟩
    have stands : Stands y.store y.trace b g.act x := by
      by_cases called : ∃ entry args dests resume, c = .call entry args dests resume
      · obtain ⟨entry, args, dests, resume, rfl⟩ := called
        have atReturn : DescribedSoFar (R := R) src env start received y later := by
          rcases List.suffix_cons_iff.mp sub with eq | earlier'
          · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
            exact so
          · exact soFar_before so earlier'
        exact calls covered R w permits src env start received h free n n1 y earlier later s strand g store events entry args dests resume atReturn
          livey between mine row.ready row.running res actsy firsty i j b out x at'.point at'.body at'.left usable
      · obtain ⟨fn2, j2, b2, o2, val, rt, releasing, point2, body2, left2, agree⟩ :=
          left_first (R := w.realized src env start received) good exy livey between mine changed row.ready row.running res
            exits (fun entry args dests resume eq => called ⟨entry, args, dests, resume, eq⟩) actsy firsty
        have same : some (i, j) = some (fn2, j2) := point.symm.trans point2
        cases same
        obtain rfl : b = b2 := Option.some.inj (body.symm.trans body2)
        obtain rfl : out = o2 := Option.some.inj (at'.left.symm.trans left2)
        exact stands_of_agrees agree usable
    have stands := back stands
    rw [own] at stands
    exact ⟨stands_push S stands, counted⟩

end DescribeProof.RootsLive
end Kernel
