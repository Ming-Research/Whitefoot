module

public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.Forms.ListDelivery
public import Whitefoot.DescribeProof.Forms.PartMoves
public import Whitefoot.DescribeProof.Forms.Hidden

/-!
# List slots across a part move (#2122)

The operand prefix consumes only open places. The writes to held
bindings and the releases of the original owners also avoid every
reserved slot. Compare stores after accounting for the pending releases.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof SourceCopies

theorem open_separate {p : Place} (hp : p.Open) (act : ActId) (j : Nat) :
    p.overlaps (listSlot act j) = false := by
  have reserved : ¬ OpenName s!"#list{j}" := fun h =>
    h.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) (by
      show "#list".toList <+: ("#list" ++ toString j).toList
      rw [String.toList_append]
      exact List.prefix_append _ _)
  exact overlaps_root (open_root reserved hp)

/-- The binding that holds an offset is no list slot either. -/
theorem root_separate {x : String} (h : HoldRoot x) (act : ActId) (j : Nat) :
    (Place.binding act x).overlaps (listSlot act j) = false := by
  refine overlaps_root fun eq => h.apart (x := s!"#list{j}") (fun open_ => ?_) ?_ (Root.binding.inj eq).2
  · refine open_.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) ?_
    show "#list".toList <+: ("#list" ++ toString j).toList
    rw [String.toList_append]
    exact List.prefix_append _ _
  · intro pre
    have pre : "#at".toList <+: ("#list" ++ toString j).toList := pre
    rw [String.toList_append, show "#at".toList = ['#', 'a', 't'] by decide,
      show "#list".toList = ['#', 'l', 'i', 's', 't'] by decide] at pre
    simp at pre

variable {r : StrandReach} {act : ActId} {u t : Store} {acc events : List RowEvent} {ctl : Control SourcePt}

/-- Stop the comparison at the actual continuation, before any writes
or control effects it may perform. -/
theorem operand_keeps (act : ActId) {post : Row SourcePt → Prop} {row : Row SourcePt}
    (path : OperandPrefix post row) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r row u acc = .ok t events ctl) :
    ∃ next v more, post next ∧ StorePlain v ∧ execRow r next v more = .ok t events ctl ∧
      ∀ j, v.get? (listSlot act j) = u.get? (listSlot act j) := by
  induction path generalizing u acc with
  | done h => exact ⟨_, _, _, h, plain, ran, fun _ => rfl⟩
  | outside => rw [execRow] at ran; cases ran
  | read _ _ ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h _ get
      exact ih h (plain.get get) plain ran
    · cases ran
  | consume hp _ ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h v _ get put
      obtain ⟨next, w, more, ok, clean, rest, same⟩ :=
        ih h (plain.get get) (plain.put put (by intro x e; cases e)) ran
      rw [straight] at put
      exact ⟨next, w, more, ok, clean, rest, fun j =>
        (same j).trans (StateProof.get?_put_apart put (open_separate hp act j))⟩
    · cases ran

/-- Every value that reaches the continuation selects only open places. -/
theorem arguments_plain {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {args : List Tree} {k : List Held → Row SourcePt}
    (sc : ScopePlain scope ∧ ∀ a ∈ args, a.Clean) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (withAtoms prm src act scope fuel args k) u acc = .ok t events ctl) :
    ∃ hs v more, (∀ h ∈ hs, h.Plain) ∧ StorePlain v ∧ execRow r (k hs) v more = .ok t events ctl ∧
      ∀ j, v.get? (listSlot act j) = u.get? (listSlot act j) := by
  induction args generalizing k u acc with
  | nil =>
    rw [withAtoms] at ran
    exact ⟨[], u, acc, by simp, plain, ran, fun _ => rfl⟩
  | cons a tail ih =>
    let next := fun h => withAtoms prm src act scope fuel tail fun vs => k (h :: vs)
    rw [withAtoms] at ran
    obtain ⟨_, v, more, ⟨h, safe, rfl⟩, clean, rest, same⟩ := operand_keeps act
      (atom_prefix (prm := prm) (src := src) (act := act) (fuel := fuel) (n := a) (k := next)
        (post := fun row => ∃ h : Held, h.Plain ∧ row = next h) sc.1 (sc.2 a List.mem_cons_self) (fun h hh => ⟨h, hh, rfl⟩)) straight plain ran
    obtain ⟨hs, w, last, all, safe', run, kept⟩ := ih (k := fun vs => k (h :: vs))
      ⟨sc.1, fun x hx => sc.2 x (List.mem_cons_of_mem _ hx)⟩ clean rest
    refine ⟨h :: hs, w, last, ?_, safe', run, fun j => (kept j).trans (same j)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact safe
    · exact all x mem

/-- A successful host row ends immediately after passing the arguments.
Each host write is selected by one of those plain values. -/
theorem host_slots {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {args : List Tree} {mk : SourcePt → List Passed → SourcePt} {target : CallTarget}
    {dest : Place} {resume : Option SourcePt} {fn : HostFn} {vs : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (names : ∀ p ∈ target.params, PlainName p.1)
    (sc : ScopePlain scope ∧ ∀ a ∈ args, a.Clean) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (targetRow mk prm src act scope fuel target args dest resume) u acc =
      .ok t events (.host fn vs waits d writes next)) :
    d = dest ∧ resume = some next ∧ (∃ names, target.kind = .host fn names false) ∧
    (∀ j, t.get? (listSlot act j) = u.get? (listSlot act j)) ∧
    ∀ j, ∀ p ∈ writes, p.overlaps (listSlot act j) = false := by
  unfold targetRow at ran
  obtain ⟨hs, v, more, safe, _, rest, same⟩ := arguments_plain sc straight plain ran
  unfold enterTarget withPassed at rest
  cases passed : passArgs target.params hs with
  | error why => simp [passed, execRow] at rest
  | ok params =>
    have clean := passArgs_plain passed names safe
    rw [passed] at rest
    cases resume with
    | none => cases rest
    | some q =>
      cases kind : target.kind with
      | supplied entry => rw [kind] at rest; cases rest
      | host hostFn written ends =>
        rw [kind] at rest
        cases ends with
        | true =>
          simp only [↓reduceIte] at rest
          split at rest <;> cases rest
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, execRow] at rest
          cases rest
          refine ⟨rfl, rfl, ⟨written, rfl⟩, same, ?_⟩
          intro j p mem
          obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp mem
          have all := boundArgs_plain (refs := referencesOf target.params) clean
          cases found : (boundArgs (referencesOf target.params) params).lookup x with
          | none => simp [found] at hp
          | some h =>
            rw [found] at hp
            obtain ⟨a, ha, rfl⟩ := SourceNames.lookup_mem found
            exact open_separate ((all a ha).2 p (List.mem_append_left _ hp)) act j

/-- Stop the operation walk immediately after the result is computed.
Only the operand prefix can have touched storage at that point. -/
theorem operation_slots {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {e : Tree} {σ : StateSetting} {sp : SourceStateParams σ} {caller : String}
    {dc : DeclaredCall σ} {v : Owned}
    (sc : ScopePlain scope ∧ e.Clean) (straight : r.redirect = []) (plain : StorePlain u)
    (decl : declaredCall? prm sp src caller e = some dc) (here : dc.endsRow = false)
    (walk : Walks (Q := SourcePt) r u (withExpr prm src act scope fuel e) (.gives t events (.owned v))) :
    ∀ j, t.get? (listSlot act j) = u.get? (listSlot act j) := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, row, _, _, _, _, kids, _, resolves, _⟩
  · cases here
  · cases here
  have ran := walk (fun _ => .finish (.ret [])) []
  have all := SourceNames.operandTrees sc.2
  unfold operandsOf at all
  rw [kids] at all
  simp only [withExpr, kids, resolves, execRow, List.nil_append] at ran
  obtain ⟨hs, _, _, _, _, rest, same⟩ := arguments_plain ⟨sc.1, all⟩ straight plain ran
  unfold fromResult at rest
  split at rest
  · split at rest <;> cases rest
    exact same
  · cases rest

/-- Both body calls and supplied targets evaluate this prefix. The result
does not require a successful parameter conversion as a premise. -/
theorem arguments_kept {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {args : List Tree} {k : List Held → Row SourcePt}
    (sc : ScopePlain scope ∧ ∀ a ∈ args, a.Clean) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (withAtoms prm src act scope fuel args k) u acc = .ok t events ctl) :
    ∃ hs v more, StorePlain v ∧ execRow r (k hs) v more = .ok t events ctl ∧
      ∀ j, v.get? (listSlot act j) = u.get? (listSlot act j) := by
  obtain ⟨hs, v, more, _, safe, run, kept⟩ := arguments_plain sc straight plain ran
  exact ⟨hs, v, more, safe, run, kept⟩

private theorem holds_slots {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {pos : SPos} {held : List (String × Tree)} {c : Control SourcePt}
    (names : ∀ a ∈ held, SourceNames.HoldName a.1) (trees : ∀ a ∈ held, a.2.Clean) (sc : ScopePlain scope)
    (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (holdAll prm src act scope fuel pos held (.finish c)) u acc = .ok t events ctl) :
    ctl = c ∧ ∀ j, t.get? (listSlot act j) = u.get? (listSlot act j) := by
  induction held generalizing u acc with
  | nil =>
    rw [holdAll, execRow] at ran
    cases ran
    exact ⟨rfl, fun _ => rfl⟩
  | cons pair tail ih =>
    obtain ⟨x, a⟩ := pair
    let p := Place.binding act (binderName x pos)
    let next := holdAll prm src act scope fuel pos tail (.finish c)
    have hp : HoldRoot (binderName x pos) := (SourceNames.names_root (names (x, a) List.mem_cons_self) pos)
    rw [holdAll] at ran
    obtain ⟨_, v, more, ⟨h, hh, rfl⟩, clean, rest, same⟩ := operand_keeps act
      (atom_prefix (prm := prm) (src := src) (act := act) (fuel := fuel) (n := a)
        (k := fun h => .write p h next) (post := fun row => ∃ h : Held, h.Plain ∧ row = .write p h next)
        sc (trees (x, a) List.mem_cons_self) (fun h hh => ⟨h, hh, rfl⟩)) straight plain ran
    rw [execRow] at rest
    dsimp only at rest
    split at rest
    · rename_i _ _ put
      obtain ⟨done, kept⟩ := ih (fun b mem => names b (List.mem_cons_of_mem _ mem))
        (fun b mem => trees b (List.mem_cons_of_mem _ mem))
        (clean.put put (by intro x e; cases e; exact hh)) rest
      rw [straight] at put
      exact ⟨done, fun j => (kept j).trans
        ((StateProof.get?_put_apart put (root_separate hp act j)).trans (same j))⟩
    · cases rest

variable {R : Reader} {program : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand st1 : Strand SourcePt} {fn : SourceFn} {s0 e : Tree}
  {st0 : State (R.setting program)} {inputs : SValuation → Prop} {es : List Tree} {i : Nat} {move : PartMove}

theorem hold_keeps (premises : DescribePremises w permits program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (reach : Reaches (R.started program start received) env (Machine.start (R.started program start received)) m)
    (here : Here R program m prior s f strand fn s0 st0 inputs)
    (stageAt : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, false))
    (item : es[i]? = some e)
    (moves : partMove? (scopeAt fn f.point.pos) (.node "return_stmt" [e]) = some move)
    (ran : execRow strand.reach (Code.rowAt (R.code program) f.point f.act) m.store [] = .ok t events ctl)
    (step : stepBy (R.code program) env m s = some m1) (found : m1.strand? s = some st1) :
    st1.goesOn = some { f with point := { f.point with phase := 20 + 2 * i + 1 } } ∧
      Earlier f.readAct i m.store (m1.store.emptied st1.owedPlaces) := by
  have jumps : PlainJump R program m f strand :=
    fun _ _ _ jump => here.ordinary_step premises free reach
      ((stepBy_started (R.started program start received) env m s).trans step) jump
  have phase := (stage_phase stageAt).2
  unfold leavePhase at phase
  rcases here.source_or_blocked (by unfold runLeavePhase; omega) jumps with ⟨_, row⟩ | blocked
  rotate_left
  · exact ((blocked (fun _ _ _ => False) False).ok ran).elim
  obtain ⟨pi, info, stmt, scope, _, _⟩ := position_info here.stands
  have holds : Code.rowAt (R.code program) f.point f.act =
      holdRow (fun q _ => q) (R.params program) (R.source program) f.point f.readAct pi move (20 + 2 * i + 1) := by
    rw [row, ← here.own]
    unfold sourceRowOf sourceRowWith
    simp only [here.caller, here.fn_, info, stmt, stageAt]
    unfold listRow
    simp only [item, scope, moves, Bool.false_eq_true, ↓reduceIte]
  have clean := SourceNames.posInfo_plain (premises.contexts.names.source fn here.mem) info
  have sc := clean.scope
  rw [scope] at sc
  have single := listStage_clean (stmt ▸ clean.stmt : s0.stmt.Clean) stageAt e (List.mem_of_getElem? item)
  obtain ⟨_, held, trees, _⟩ := SourceNames.partMove_plain sc.plain (SourceNames.single single) moves
  have straight : strand.reach.redirect = [] := here.reach_plain
  have run := ran
  rw [holds, holdRow] at run
  cases remains : (R.params program).remaining f.point f.readAct move.ended with
  | none => rw [remains] at run; cases run
  | some left =>
    rw [remains] at run
    obtain ⟨rfl, same⟩ := holds_slots held trees clean.scope.plain straight (machine_plain premises.static
      (fun u source before step => premises.contexts.places u m source before (free u before) step) reach).store run
    have recording := ExitHistory.recording (premises.runsAt free reach).owned.1
    obtain ⟨st, callers, at_, mode, frames, pending, store, _⟩ := exit_step recording (reached_bare reach) here.ready here.at_ ran step
    obtain rfl := Option.some.inj (found.symm.trans at_)
    refine ⟨by unfold Strand.goesOn; rw [mode, frames]; rfl, ?_⟩
    rw [store]
    refine Earlier.emptied (fun j _ => same j) ?_
    intro j _ p mem
    unfold Strand.owedPlaces at mem
    rw [pending, straight] at mem
    obtain ⟨z, hz, eq⟩ := List.mem_filterMap.1 mem
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    have place : y.1 = p := Option.some.inj eq
    have belongs : p ∈ left.map (·.1) := List.mem_map.2 ⟨y, hy, place⟩
    rw [premises.reads.places.remains _ _ _ _ remains] at belongs
    obtain ⟨name, member, rfl⟩ := List.mem_map.1 belongs
    obtain ⟨x, look⟩ := (partMove_ended moves).2.2 name member
    exact open_separate (binding_open (sc.lookup look)) _ _

end Kernel.FormsProof.ListStage
