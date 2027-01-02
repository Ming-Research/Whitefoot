module

public import Whitefoot.DescribeProof.InPlaceSettling
public import Whitefoot.DescribeProof.Forms.Returning.ScopeHas
public import Whitefoot.DescribeProof.Forms.Returning.LateRows
public import Whitefoot.DescribeProof.Forms.Returning.ExitNames
public import Whitefoot.DescribeProof.Forms.Returning.SecondRow

/-!
# A result saved for a later return row

A return, or a failed propagation, of an operation's value can go on at
a row that releases bindings, joins calls or completes an atomic
statement. The value waits in a hidden slot, and the exit still names
it. Both statements save it the same way (`Saving`), so one walk covers
the row as written and the row after a part move.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

section Rows

variable {σ : StateSetting} {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt} {stmt : Tree}

/-- An edge that owes no release of its own writes nothing. -/
theorem edge_still {info : PosLookup} {act : ActId} {reach : StrandReach} {pos : SPos} {ph : Nat}
    {established own : List String} {target : Option Arrival} {first : List (Place × (Owned → List ObjId))}
    {u store : Store} {before events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (edge (fun q _ => q) prm info fn act pos ph established target first own) u before =
      .ok store events ctl) : store = u ∧ events = before := by
  unfold edge at ran
  cases dest : target.map (throughCompletion fn.body pos ph) with
  | none =>
    rw [dest] at ran
    dsimp only at ran
    rw [execRow] at ran
    cases ran
  | some q =>
    obtain ⟨⟨p, k⟩, passed⟩ := q
    rw [dest] at ran
    dsimp only at ran
    split at ran <;> rw [execRow] at ran <;> cases ran <;> exact ⟨rfl, rfl⟩

/-- Inside an atomic statement the row saves the value and takes the edge
to the point that completes the statement. -/
theorem deferred_completion {act : ActId} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt} {taken : List String}
    (phase : pt.phase = 0) (via : leavesVia prm fn stmt pt taken = some 12)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl) :
    execRow reach (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase [] (some ((pt.pos, 12), []))) store events =
      .ok store events ctl := by
  have inside : (atomicAround fn.body pt.pos).isSome = true := by
    cases atomic : (atomicAround fn.body pt.pos).isSome with
    | true => rfl
    | false =>
      simp only [leavesVia, phase, routeReturn, atomic, Bool.false_eq_true, ↓reduceIte] at via
      split at via
      · exact absurd (Option.some.inj via) (by decide)
      split at via
      · cases via
      · exact absurd (Option.some.inj via) (by decide)
  unfold returningRow at ran
  split at ran
  · rw [execRow] at ran
    cases ran
  next count =>
    have one : fn.results.length = 1 := single_count count
    have single : ((List.range 1).map (returnedSlot act pt.pos)).zip [Held.owned v] =
        [(returnedSlot act pt.pos 0, .owned v)] := rfl
    rw [one, single, ite_eq_right (by simp [phase])] at ran
    change execRow reach (.write (returnedSlot act pt.pos 0) (.owned v)
      (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase [] (some ((pt.pos, 12), [])))) u own = _ at ran
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · obtain ⟨sameStore, sameEvents⟩ := edge_still ran
      rw [← sameStore, ← sameEvents] at ran
      exact ran
    · cases ran

/-- The saved value goes on at the phase the symbolic edge names. -/
theorem deferred_follows {act : ActId} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {v : Owned} {ctl : Control SourcePt} {s0 : Tree} {p : Nat}
    (stands : stmtAt fn.body pt.pos = some s0) (caller : pt.caller = none)
    (each : ReleasesEach prm) (named : pt.fn = fn.name) (plain : reach.redirect = []) (phase : pt.phase = 0)
    (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (returningRow prm src fn pt act stmt [.owned v]) u own = .ok store events ctl)
    (via : leavesVia prm fn stmt pt (takenAt prm src fn.name fn.body stmt pt.pos pt.phase) = some p) :
    FollowsAt { fn := pt.fn, pos := pt.pos, phase := p } ctl := by
  obtain ⟨q, route, _, _, cleanup, wait⟩ := deferred_delivery each named plain phase later ran
  obtain rfl := Option.some.inj (route.symm.trans via)
  have at_ : ∀ n, ({ pt with phase := n } : SourcePt) = { fn := pt.fn, pos := pt.pos, phase := n } := by
    intro n
    show (⟨pt.fn, pt.pos, n, pt.caller⟩ : SourcePt) = ⟨pt.fn, pt.pos, n, none⟩
    rw [caller]
  rcases deferred_phase phase via with rfl | rfl | rfl
  · have goes := cleanup rfl
    rw [at_] at goes
    exact .inr ⟨_, _, goes⟩
  · refine own_execRow_finishes reach ?_ (deferred_completion phase via ran)
    unfold edge
    rw [Option.map_some, Formed.stays_here stands]
    dsimp only
    rw [named]
    split
    · exact .finish _ (.inl rfl)
    · exact .finish _ (.inr ⟨_, _, rfl⟩)
  · have goes := wait rfl
    rw [at_] at goes
    exact .inl goes

/-- An edge to one arrival is the only one of its kind. -/
theorem edge_unique {names : List String} {k : Nat} {target : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} {d e : SymEdge σ} (hd : d ∈ mkEdge fn pt names k target acts none owns)
    (he : e ∈ mkEdge fn pt names k target acts none owns) : e = d := by
  unfold mkEdge at hd he
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none => simp [h] at hd
  | some q =>
    rw [h] at hd he
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hd he
    exact he.trans hd.symm

/-- The walk takes no act of an edge that passes no loop header. -/
theorem walk_here {e : SymEdge σ} (none_ : e.passed = []) (acts : List (Act σ)) :
    walkLeaves e acts = ([], acts) := by
  unfold walkLeaves
  rw [List.partition_eq_filter_filter]
  refine Prod.ext (List.filter_eq_nil_iff.2 ?_) (List.filter_eq_self.2 ?_) <;> intro act _ <;>
    cases act <;> simp [none_]

theorem rest_closed (phase : Nat) : Opening.Closed (returnRest σ prm fn pt stmt phase) := by
  unfold returnRest
  split
  · exact Opening.closed_map fun _ => rfl
  · exact Opening.closed_nil

end Rows

/-- An act that gives the state no root of another place opens none. -/
theorem unopened_closed {σ : StateSetting} {act : Act σ} (shut : Opening.opening act = false) :
    Formed.opening act = false := by
  cases act <;> first | rfl | cases shut

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {t u : Store} {events acc : List RowEvent} {control : Control SourcePt}
  {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 stmt : Tree}
  {initial S : State (R.setting src)} {inputs held incoming : SValuation → Prop}
  {cut a : ArrivalAt (R.setting src)} {done : List (Act (R.setting src))}
  {temps : List String} {name : String} {v : Owned}

variable (R src m prior s f) in
/-- The row is about to save the value `v`, with the store `u` and the
records `acc`. The acts `done` lead from the operation's continuation to
the arrival `a`, where the exit's `name` has this value. The names `temps`
are the bindings only those acts had. -/
structure Saving (S : State (R.setting src)) (inputs : SValuation → Prop) (cut : ArrivalAt (R.setting src))
    (done : List (Act (R.setting src))) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop)
    (u : Store) (acc : List RowEvent) (temps : List String) (name : String) (v : Owned) : Prop where
  along : AlongFrom R src m prior s f S inputs (some cut) done a held
  valid : ValidAs m s f.readAct acc (S.applyAll done) a
  beside : FormsProof.Beside f.readAct temps a.store u
  names : ∀ x, FormsProof.HasRoot (S.applyAll done) x ↔ x ∉ temps ∧ FormsProof.HasRoot S x
  reserved : ∀ x ∈ temps, ¬ OpenName x
  places : ∀ r, a.place r = (R.reading src m prior s f).place r
  early : ∀ root, .leave root ∈ done → ∀ fn, (R.source src).fn? f.point.fn = some fn → ∀ pos, root ∉ rootsBefore fn pos
  own : ∀ root, .leave root ∈ done → referentBinding root = none
  closed : Opening.Closed done
  content : ∀ w, held w →
    contentIn (evalAll (R.setting src) w (S.applyAll done)) ((S.applyAll done).canon name) = some (.owned v)

theorem Saving.leaves (o : Saving R src m prior s f S inputs cut done a held u acc temps name v)
    (laws : StateLaws (R.setting src)) (named : FormalsNamed S) (wf : S.WellFormed = true)
    (formed : S.actsFormed done = true) :
    ∀ pre root post, done = pre ++ .leave root :: post → (S.applyAll pre).formal? root = none := by
  intro pre root post eq
  have first := formed
  rw [eq, actsFormed_append, Bool.and_eq_true] at first
  exact (named.acts laws (StateProof.Extend.wellFormed_iff.1 wf) first.1).own
    (o.own root (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self))

/-- The store after the row differs from the arrival's at the slot and
the temporaries alone, and no root of the state is one of them. -/
theorem Saving.slot (o : Saving R src m prior s f S inputs cut done a held u acc temps name v)
    (here : Here R src m prior s f strand fn s0 initial incoming)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (later : ∀ rs, control ≠ .ret rs)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events control)
    (delivery : execRow strand.reach
      (returningRow (R.params src) (R.source src) fn (opening f.point) f.readAct stmt [.owned v]) u acc =
        .ok t events control) {p : Nat}
    (via : leavesVia (R.params src) fn stmt (opening f.point)
      (takenAt (R.params src) (R.source src) fn.name fn.body stmt f.point.pos (opening f.point).phase) = some p) :
    RowLeaves m s f.readAct events t (S.applyAll done) a [] (hiddenName s!"ret{0}" f.point.pos :: temps) [] ∧
      (p = 14 → control = .goto { opening f.point with phase := 14 }) := by
  have absent : ¬ FormsProof.HasRoot initial (hiddenName s!"ret{0}" f.point.pos) := by
    rintro ⟨r, mem, eq⟩
    obtain ⟨wf, typed⟩ := (RootTypes.coded R src h.accepts h.reads h.laws here.mem).rows
      f.point here.named initial here.state here.caller
    exact (root_apart_at h.reads here.mem (typed_root_kind wf typed r mem)
      (.inr rfl)).2 f.point.pos (eq.trans (congrArg (hiddenName · f.point.pos) return_slot_name))
  have atCut := edge_has_root h.accepts h.reads h.laws here.state here.wellFormed o.along.edgeFrom
  obtain ⟨beside, log, _, wait⟩ := deferred_delivery_at (pt := opening f.point) h.reads.places.releases here.named
    here.reach_plain rfl later delivery via o.beside
  have reserved : ¬ OpenName (hiddenName s!"ret{0}" f.point.pos) := return_slot_reserved f.point.pos
  have valid := slot_write_valid_as (g := f) (strand := strand) h free reach ran reserved log o.valid
  refine ⟨⟨by rw [List.append_nil]; exact valid, beside, fun x hx => .inr ?_, fun _ _ no => nomatch no⟩, wait⟩
  rcases List.mem_cons.1 hx with rfl | mem
  · exact ⟨reserved, fun r hr eq => absent ((atCut _).1 ((o.names _).1 ⟨r, hr, eq⟩).2)⟩
  · exact ⟨o.reserved x mem, fun r hr eq => ((o.names x).1 ⟨r, hr, eq⟩).1 mem⟩

/-- Take the edge that leaves with the value saved. Only the edge to
phase 4 has acts of its own, which consume what the return releases. -/
theorem Saving.goes (o : Saving R src m prior s f S inputs cut done a held u acc temps name v)
    (writes : WritesTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 initial incoming)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (later : ∀ rs, control ≠ .ret rs)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events control)
    (delivery : execRow strand.reach
      (returningRow (R.params src) (R.source src) fn (opening f.point) f.readAct stmt [.owned v]) u acc =
        .ok t events control) {p k : Nat}
    (via : leavesVia (R.params src) fn stmt (opening f.point)
      (takenAt (R.params src) (R.source src) fn.name fn.body stmt f.point.pos (opening f.point).phase) = some p)
    (phase : f.point.phase = 0 ∨ f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (binds : bindsAfter stmt = bindsAfter s0)
    (leaves : ∀ pre root post, done = pre ++ .leave root :: post → (S.applyAll pre).formal? root = none)
    {d : SymEdge (R.setting src)} {rest : List (Act (R.setting src))}
    (is : returnRest (R.setting src) (R.params src) fn (opening f.point) stmt p = rest)
    (mem : d ∈ mkEdge fn (opening f.point) [] k (some ((f.point.pos, p), [])) (done ++ rest) none [])
    (onEdge : FormsProof.OnEdge R src f S (done ++ rest)) :
    ∃ own roots aside b out, ActsTaken (R.setting src) (S.applyAll done) rest a b held out ∧
      GoingCut R src m prior s f S inputs (some cut) strand.reach d t events control
        (done ++ rest) own [] roots aside b out := by
  subst is
  have plain : s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" := by
    rcases kind with is | ⟨is, _⟩ <;> rw [is] <;> decide
  have give : s0.stmt.prod ≠ "give_stmt" := by
    rcases kind with is | ⟨is, _⟩ <;> rw [is] <;> decide
  obtain ⟨left, wait⟩ := o.slot here h free reach later ran delivery via
  rcases deferred_phase (pt := opening f.point) rfl via with rfl | rfl | rfl
  · have none_ : atomicAround fn.body f.point.pos = none := by
      cases inside : atomicAround fn.body f.point.pos with
      | none => rfl
      | some q => simp [leavesVia, opening, routeReturn, inside] at via
    have quiet : leavingRootsBy posInfo fn f.point.pos 0 f.point.pos 4 [] = [] :=
      leaving_same here.stands give (by decide) rfl
        ((level_scope here.stands plain none_ (by decide) (by decide)).trans
          (level_scope here.stands plain none_ (by decide) (by decide)).symm)
    change d ∈ mkEdge fn ⟨f.point.fn, f.point.pos, 0, f.point.caller⟩ [] k (some ((f.point.pos, 4), [])) _ none [] at mem
    rw [mkEdge_here here.stands quiet, List.mem_singleton] at mem
    have dst : d.dst = { f.point with phase := 4 } := by
      rw [mem]
      show (⟨f.point.fn, f.point.pos, 4, none⟩ : SourcePt) = ⟨f.point.fn, f.point.pos, 4, f.point.caller⟩
      rw [here.caller]
    have low : f.point.phase < 20 ∧ f.point.phase ≠ 5 ∧ f.point.phase ≠ 6 := by
      rcases phase with is | is <;> rw [is] <;> decide
    have scope : returnScope posInfo fn stmt f.point.pos (opening f.point).phase [] =
        returnScope posInfo fn stmt f.point.pos f.point.phase [] := by
      have same : pointScopeBy posInfo fn f.point.pos 0 = pointScopeBy posInfo fn f.point.pos f.point.phase := by
        rcases phase with is | is <;> rw [is]
        exact second_scope here.stands plain
      unfold returnScope
      show [] ++ (pointScopeBy posInfo fn f.point.pos 0).filter _ = _
      rw [same]
    have atPoint : f.point = ⟨fn.name, f.point.pos, f.point.phase, none⟩ := by
      show (⟨f.point.fn, f.point.pos, f.point.phase, f.point.caller⟩ : SourcePt) = _
      rw [here.named, here.caller]
    have state : R.stateAt src (SPt.of ⟨fn.name, f.point.pos, f.point.phase, none⟩) = some initial := by
      rw [← atPoint]
      exact here.state
    obtain ⟨b, out, taken, _, going⟩ := deferred_consumptions writes here h free reach later ran delivery via
      o.along o.valid o.beside o.names o.places o.early leaves dst (by rw [mem]) onEdge
      (by
        rw [scope]
        exact Scope.scope_has h.accepts h.reads h.laws here.mem here.stands kind binds low.1 low.2.1 low.2.2 state)
      (fun outside next found => by
        rw [scope]
        exact Scope.scope_stays h.accepts h.reads h.laws here.mem here.stands outside kind binds
          low.1 low.2.1 low.2.2 found)
      o.reserved
    exact ⟨_, _, _, b, out, taken, going⟩
  · have rest : returnRest (R.setting src) (R.params src) fn (opening f.point) stmt 12 = [] := rfl
    rw [rest, List.append_nil] at mem
    rw [rest, List.append_nil]
    have went := (does_edge_by (Site := True) (prm := R.params src) (pt := opening f.point) (hidden := [])
      (established := []) (extra := []) (first := []) (k := k) (owns := [])
      (target := some ((f.point.pos, 12), []))
      (es := mkEdge fn (opening f.point) [] k (some ((f.point.pos, 12), [])) done none [])
      (r := strand.reach) here.named rfl
      (fun pt gone _ member => h.reads.places.releases.leaving pt f.readAct gone member)
      (fun _ no => nomatch no) (fun _ no => nomatch no)
      (fun q ph x mem => (leaving_own (params_own h.reads here.mem) _ _ q ph x mem).1)
      (fun _ no => nomatch no) o.early leaves (fun act there => unopened_closed (o.closed act there)) o.places o.along left
      (by
        intro e mem
        rw [List.map_nil, List.append_nil] at mem
        exact mem)).1 _ _ _ (deferred_completion (pt := opening f.point) rfl via delivery)
    obtain ⟨e, member, _, _, _, own, roots, _, _, ends, going⟩ := went
    obtain rfl := edge_unique mem member
    exact ⟨own, roots, _, a, held, .nil _ _ _, ⟨going, ends, fun _ no => nomatch no⟩⟩
  · have rest : returnRest (R.setting src) (R.params src) fn (opening f.point) stmt 14 = [] := rfl
    rw [rest, List.append_nil] at mem
    rw [rest, List.append_nil]
    have none_ : atomicAround fn.body f.point.pos = none := by
      cases inside : atomicAround fn.body f.point.pos with
      | none => rfl
      | some q => simp [leavesVia, opening, routeReturn, inside] at via
    have quiet : leavingRootsBy posInfo fn f.point.pos 0 f.point.pos 14 [] = [] :=
      leaving_same here.stands give (by decide) rfl
        ((level_scope here.stands plain none_ (by decide) (by decide)).trans
          (level_scope here.stands plain none_ (by decide) (by decide)).symm)
    change d ∈ mkEdge fn ⟨f.point.fn, f.point.pos, 0, f.point.caller⟩ [] k (some ((f.point.pos, 14), [])) done none [] at mem
    rw [mkEdge_here here.stands quiet, List.mem_singleton] at mem
    have dst : control = .goto d.dst := by
      rw [wait rfl, mem]
      show Control.goto (⟨f.point.fn, f.point.pos, 14, f.point.caller⟩ : SourcePt) =
        .goto ⟨f.point.fn, f.point.pos, 14, none⟩
      rw [here.caller]
    have acts : d.acts = done := by rw [mem]
    refine ⟨[], [], hiddenName s!"ret{0}" f.point.pos :: temps, a, held, .nil _ _ _, {
      acts := ⟨[], by rw [acts, List.map_nil, List.append_nil], .refl _⟩
      ordered := by rw [acts, List.nil_append, List.map_nil, List.append_nil]
      only := fun _ no => nomatch no
      early := o.early
      leaves := leaves
      bound := fun _ no => by cases no
      extras := fun _ no => nomatch no
      leads := .inl ⟨.inl dst, rfl⟩
      hidden := fun _ no => nomatch no
      along := o.along
      places := o.places
      left := ?_ }⟩
    rw [dst]
    exact left

end Walk

section Arrival

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 stmt : Tree}
  {initial : State (R.setting src)} {inputs domain args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before done rest : List (Act (R.setting src))}
  {p k : Nat} {gone : List String}

/-- The acts after the operation, with the names a part move held last.
The edge stays at the statement, so the walk takes them all. -/
theorem deferred_arguments
    (stands : stmtAt fn.body g.point.pos = some s0)
    (mem : ed ∈ mkEdge fn (opening g.point) [] k (some ((g.point.pos, p), [])) before (some c) [])
    (lift : e = leaving g.point gone ed) (call : e.call = some actual)
    (steps : c.after = done ++ rest) :
    actual.info = c.info ∧ e.passed = [] ∧ ∃ tail, walkLeaves e actual.after = ([], done ++ tail) := by
  obtain ⟨left, shape, _⟩ := resumed_edge mem
  have passed : ed.passed = [] := by
    simp only [mkEdge, opening, Option.map_some, Formed.stays_here stands, Option.toList_some,
      List.map_cons, List.map_nil, List.mem_singleton] at mem
    rw [mem]
  have quiet : e.passed = [] := by
    rw [lift]
    simpa only [leaving, shape] using passed
  simp only [lift, leaving, shape, Option.some.injEq] at call
  subst actual
  refine ⟨rfl, quiet, rest ++ left.map Act.leave ++ gone.map Act.leave, ?_⟩
  rw [walk_here quiet, steps]
  simp only [List.append_assoc]

/-- The acts after the operation reach the saving point, take the edge and
let the held names leave. The next row then finds the exit's value in the slot. -/
theorem deferred_receives {name : String}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (later : ∀ rs, ctl ≠ .ret rs)
    (via : leavesVia (R.params src) fn stmt (opening g.point)
      (takenAt (R.params src) (R.source src) fn.name fn.body stmt g.point.pos (opening g.point).phase) = some p)
    (phase : g.point.phase = 0 ∨ g.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    (binds : bindsAfter stmt = bindsAfter s0)
    (mem : ed ∈ mkEdge fn (opening g.point) [] k (some ((g.point.pos, p), [])) before (some c) [])
    (is : returnRest (R.setting src) (R.params src) fn (opening g.point) stmt p = rest) (steps : c.after = done ++ rest)
    (lift : e = leaving g.point gone ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial domain a args)
    (off : ∀ x ∈ gone, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x))
    (exits : ∀ y ∈ (R.symbolic src).exits, y.point.fn = g.point.fn → y.point.pos = g.point.pos → y.value = name)
    (resume : ∀ own r targs, CalledInPlace R src made s g actual.info.callee targs a.store own r →
      let b := { a with history := R.history src (made.afterRow s a.store own).trace }
      let S := callContinuation (R.setting src) (initial.applyAll e.acts) actual.info
      let vs := FromCall (initial.applyAll e.acts) actual.info a b (.owned r) args
      EdgeFrom R src made earlier s g S b vs →
      ∀ result, ResultEntry (R.setting src) actual.info result → result.held = .owned r →
      ∃ x held u temps v, Saving R src made earlier s g S vs b done x held u own temps name v ∧
        execRow strand.reach
          (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct stmt [.owned v]) u own =
            .ok store events ctl) :
    Receives R src m prior s f made earlier g e actual initial a args := by
  obtain ⟨_, quiet, _⟩ := deferred_arguments here.stands mem lift call steps
  intro own r targs called b S vs T origin result typed held admits follow
  obtain ⟨x, from_, u, temps, v, saved, delivery⟩ := resume own r targs called origin result typed held
  obtain ⟨left, shape, d, member, dst, _, acts, _⟩ := resumed_edge mem
  have ends : e.src = g.point ∧ e.dst.caller = none ∧ d.dst = e.dst := by
    refine ⟨by rw [lift]; simp only [leaving, shape], ?_, by rw [lift]; simpa only [leaving, shape] using dst⟩
    have at0 := mem
    simp only [mkEdge, opening, Option.map_some, Formed.stays_here here.stands, Option.toList_some,
      List.map_cons, List.map_nil, List.mem_singleton] at at0
    rw [lift]
    simp only [leaving, shape]
    rw [at0]
  have after : actual.after = c.after ++ left.map Act.leave ++ gone.map Act.leave := by
    have whole := call
    simp only [lift, leaving, shape, Option.some.injEq] at whole
    rw [← whole]
  have shut : Opening.Closed rest := by
    rw [← is]
    exact rest_closed p
  obtain ⟨_, pre, _, wf, grown⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  obtain ⟨_, _, _, good⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have whole : walkLeaves e actual.after =
      ([], (done ++ rest) ++ (left ++ gone).map Act.leave) := by
    rw [walk_here quiet, after, steps, List.map_append, List.append_assoc]
  rw [whole] at good
  change S.actsFormed ((done ++ rest) ++ (left ++ gone).map Act.leave) = true at good
  rw [actsFormed_append, Bool.and_eq_true] at good
  have first := good.1
  rw [actsFormed_append, Bool.and_eq_true] at first
  have arg := at_
  rw [whole] at arg
  change ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
    ((done ++ rest) ++ (left ++ gone).map Act.leave) initial domain a args at arg
  have onEdge : FormsProof.OnEdge R src g S (done ++ rest) := ⟨_, after_listed arg⟩
  have named : FormalsNamed S :=
    ((states_referents h.laws known.formed known.states _ _ here.state).acts h.laws
      (StateProof.Extend.wellFormed_iff.1 here.wellFormed) pre).same grown.known
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  rw [steps] at member
  obtain ⟨hidden, roots, aside, last, out, more, going⟩ := saved.goes writes here h free reach later row.row delivery via
    phase kind binds (saved.leaves h.laws named wf first.1) is member onEdge
  obtain ⟨same, versions⟩ := closed_keeps h.accepts h.reads h.laws writes here.ready wf admits follow
    going.along onEdge going.leaves (Opening.closed_append saved.closed shut)
    (show b.place = _ from at_.place)
  have suffix : left.map (Act.leave (σ := R.setting src)) = roots.map Act.leave := by
    have eq := acts.symm.trans going.ordered
    rw [steps, List.nil_append] at eq
    exact List.append_cancel_left eq
  have split : walkLeaves e actual.after = ([], (done ++ rest) ++ (roots ++ gone).map Act.leave) := by
    rw [whole, List.map_append, List.map_append, suffix]
  have doneWell := acts_wellFormed h.laws wf first.1
  have firstWell := acts_wellFormed h.laws wf good.1
  have tail : (S.applyAll (done ++ rest)).actsFormed ((roots ++ gone).map Act.leave) = true := by
    have leavesFormed := good.2
    rw [List.map_append, suffix, ← List.map_append] at leavesFormed
    exact leavesFormed
  have slots : SlotsAfterLeaves R src m prior s f (S.applyAll (done ++ rest))
      ((roots ++ gone).map Act.leave) last out := by
    refine deferred_slots h free ex ready arrives row here via delivery mem dst going firstWell tail ?_
    intro y there fnEq posEq z hz
    rw [exits y there fnEq posEq, State.applyAll_append]
    obtain ⟨z0, h0, keeps⟩ := StateProof.Identities.acts_keep h.laws more doneWell first.2 z hz
    exact (Grows.acts h.laws doneWell first.2).holds keeps (saved.content z0 h0)
  exact operation_walk_with (extra := []) h free known ex ready arrives row here kept live
    ends.1 ends.2.2 (by rw [ends.2.2, ends.2.1, here.caller]) call at_ gone off split
    (by rw [List.append_nil, List.nil_append]) slots going
    (Opening.closed_append saved.closed shut) same versions

end Arrival

end Kernel.DescribeProof.InPlaceCalls
