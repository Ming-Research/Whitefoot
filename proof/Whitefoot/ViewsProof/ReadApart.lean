module

public import Whitefoot.OwnProofs.PassedApart
public import Whitefoot.ViewsProof.Arguments
public import Whitefoot.ViewsProof.Targets

/-!
# A contract's reads beside a call's writes, from chapter 9's judgment (#2030)

EFF-5 compares each place a callee's contract reads through an argument with
what the callee's row writes through the others. Under the limit of what is
proved (`coarseCallsOk`) it does so with the row cut to what chapter 7 states,
and with a whole read of each range whose captured length the contract names
(`Boundary.cutRead`). `readApart_of_views` states what that gives of the
argument in chapter 7's terms (`CallWrites.ReadApart`): the path compared is
the argument's with the contract's or cut row's steps appended, which place resolution
appends to the argument's location (`PathsResolveByStep.appended`).
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

open CallAccess (callActuals)

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
  {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Where each reference argument has a path, there is a choice of one path for
each reference parameter of a list. -/
theorem choice_mem {callee : Boundary T K} {args : List CallArg}
    (located : ∀ y paths, callee.argument args y = some (.ref paths) → ∃ p, p ∈ paths) :
    ∀ xs, ∃ c, c ∈ pathChoices callee args xs
  | [] => ⟨[], List.mem_singleton.mpr rfl⟩
  | x :: xs => by
    obtain ⟨c, hc⟩ := choice_mem located xs
    unfold pathChoices
    cases e : callee.argument args x with
    | none => exact ⟨c, hc⟩
    | some a =>
      cases a with
      | ref paths =>
        obtain ⟨p, hp⟩ := located x paths e
        exact ⟨(x, p) :: c, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩
      | byValue => exact ⟨c, hc⟩

omit [DecidableEq T] in
/-- A contract's read through a reference argument, but of a range's captured
length, is in the call's footprint at each path of the argument, its kept
positions renamed as one choice of the other arguments' paths gives. -/
theorem footprint_mem {callee : Boundary T K} {args : List CallArg} {rd : ContractRead} {i : Nat}
    {paths : List CodePath} {q : CodePath} (hrd : rd ∈ callee.contractReads)
    (free : rd.read.isCapturedLength callee.params = false)
    (hi : callee.params.findIdx? (·.name == rd.read.param) = some i) (ha : args[i]? = some (.ref paths))
    (hq : q ∈ paths) (located : ∀ y paths, callee.argument args y = some (.ref paths) → ∃ p, p ∈ paths) :
    ∃ σ : Term → Term,
      ({ arg := i, declared := none,
         access := { write := false, path := { q with
           steps := q.steps ++ keepOrWiden (rd.read.steps.map (FootStep.rename σ)) } } } : CallEffect) ∈
        footprint callee args := by
  obtain ⟨c, hc⟩ := choice_mem located rd.others
  refine ⟨if rd.ofType then typePositionAtCall false callee ((rd.read.param, q) :: c)
    else positionAtCall false callee args ((rd.read.param, q) :: c), ?_⟩
  unfold footprint footprintAt
  refine List.mem_flatMap.mpr ⟨rd, List.mem_filter.mpr ⟨hrd, by simp [free]⟩, ?_⟩
  simp only [hi, ha]
  exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨c, hc, rfl⟩⟩

omit [DecidableEq T] in
/-- A range parameter whose captured length a contract reads is one
`Boundary.cutRead` reads whole. -/
theorem lengths_named {b : Boundary T K} {rd : ContractRead} (hrd : rd ∈ b.contractReads)
    (captured : rd.read.isCapturedLength b.params = true) : rd.read.param ∈ b.lengthsNamed := by
  have parts := captured
  unfold FootRead.isCapturedLength at parts
  obtain ⟨p, hp, both⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp parts).2
  obtain ⟨name, mode⟩ := Bool.and_eq_true_iff.mp both
  have name : p.name = rd.read.param := beq_iff_eq.mp name
  unfold Boundary.lengthsNamed
  refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, name⟩
  exact Bool.and_eq_true_iff.mpr ⟨mode, List.any_eq_true.mpr
    ⟨rd, hrd, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr name.symm, captured⟩⟩⟩

omit [DecidableEq T] in
/-- The boundary cut has the contract's reads: its row writes through the
parameters the whole row does. -/
theorem cutRead_contractReads (b : Boundary T K) : b.cutRead.contractReads = b.contractReads := by
  have writes : ∀ x, (b.cutRead.row.any fun e => e.cat == .writes && e.root == x) =
      b.row.any fun e => e.cat == .writes && e.root == x := by
    intro x
    have kept : (b.cut.row.any fun e => e.cat == .writes && e.root == x) =
        b.row.any fun e => e.cat == .writes && e.root == x := by
      unfold Boundary.cut
      exact List.any_map.trans rfl
    have none_ : ((b.lengthsNamed.map fun y => ({ cat := .reads, root := y, steps := [] } : Entry)).any
        fun e => e.cat == .writes && e.root == x) = false := by
      refine List.any_eq_false.mpr fun e he h => ?_
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
      exact Bool.false_ne_true (Bool.and_eq_true_iff.mp h).1
    unfold Boundary.cutRead
    dsimp only
    rw [List.any_append, kept, none_, Bool.or_false]
  have same : ∀ requirement, b.cutRead.invariantReads requirement = b.invariantReads requirement := by
    intro requirement
    unfold Boundary.invariantReads
    simp only [writes]
    rfl
  unfold Boundary.contractReads
  simp only [same]
  rfl

omit [TypeSys T] [ContractReads K] in
/-- Two paths judged disjoint both resolve, and the judgment is of their
locations in that order. -/
private theorem judged_of {o : OverlapAt T} {a b : CodePath} {l : Loc T} (h : o.disjoint a b = true)
    (hb : o.resolve b = some l) : ∃ m, o.resolve a = some m ∧ judgeLoc o.tc o.pr m l = .disjoint := by
  unfold OverlapAt.disjoint at h
  cases ha : o.resolve a with
  | none => simp [ha] at h
  | some m =>
    rw [ha, hb] at h
    exact ⟨m, rfl, beq_iff_eq.mp h⟩

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- An event that calls makes a call of chapter 9's, whose arguments are the
event's from the callee's parameter `callOffset` on, with no reference argument
before it. -/
theorem made_args {e : Ev T} {fa : Nat} {ws : List (RPlace T)} (called : e.callee = some (fa, ws)) (c : Ctx T) :
    ∃ args, e.madeCall c = some (fa, args, callOffset e) ∧
      (∀ i, args[i + callOffset e]? = (callActuals e)[i]?) ∧
      ∀ i p, args[i]? = some (.ref p) → ∃ i', i = i' + callOffset e := by
  cases e with
  | call _ xs _ _ tail =>
    cases tail with
    | true => simp [Ev.callee] at called
    | false =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at called
      obtain ⟨rfl, rfl⟩ := called
      exact ⟨xs, rfl, fun _ => rfl, fun i _ _ => ⟨i, rfl⟩⟩
  | update =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at called
    obtain ⟨rfl, rfl⟩ := called
    refine ⟨_, rfl, fun _ => rfl, fun i p here => ?_⟩
    cases i with
    | zero => cases here
    | succ i => exact ⟨i, rfl⟩
  | _ => simp [Ev.callee] at called

/-- Each of chapter 7's bodies is a function of chapter 9, whose boundary has
the body's parameters, distinct by name. -/
theorem body_view (va : ViewsAgree tc pr bodies prog states vm) {fa : Nat} {cb : Body T}
    (body : bodies[fa]? = some cb) :
    ∃ callee, boundaryOf prog (vm.name fa) = some callee ∧ cb.params = callee.bodyParams ∧
      (callee.params.map (·.name)).Nodup := by
  have cl := clauses va.program
  have there := cl.functions
  unfold functionsAgree at there
  simp only [Bool.and_eq_true] at there
  have one := List.all_eq_true.mp there.1.2 fa (List.mem_range.mpr (List.getElem?_eq_some_iff.mp body).1)
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp one
  have sig := functionsAll_at cl.signatures body hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at sig
  exact ⟨g.boundary, by simp [boundaryOf, hg], sig.1.2, sig.1.1⟩

/-- EFF-5 compares an argument named by a row entry or a contract read
with writes through other arguments. The compared path extends the
argument by the static steps of the row or the steps of the read. -/
theorem readApart_of_views (va : ViewsAgree tc pr bodies prog states vm) (limit : coarseCallsOk prog states = true)
    {fn j : Nat} {b cb : Body T} {node : Node T} (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    {st : AState T} {e : Ev T} (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st e = true)
    {fa : Nat} {ws : List (RPlace T)} (called : e.callee = some (fa, ws)) (body : bodies[fa]? = some cb)
    {f : Fn T K} {v : BodyView T} {n : Nat} {o : OverlapAt T} {site : CallSite} {callee : Boundary T K}
    (view : viewAt prog states vm fn j = some (f, v, n, o)) (makes : (v.node n).callSite? = some site)
    (calls : boundaryOf prog site.callee = some callee)
    (appends : ∀ (a : CodePath) (ss : List RStep) l, ss.any RStep.isBelow = false →
      o.resolve { a with steps := a.steps ++ ss } = some l →
      ∃ l' ts, o.resolve a = some l' ∧ l = l'.extend ts ∧ ts.length = ss.length)
    (written : callee.NamesNoSummary)
    (located : ∀ (i : Nat) (p : RPlace T), (callActuals e)[i]? = some (.ref p) → ∃ r, r ∈ resolve st p)
    {root : String} (named : (∃ entry ∈ callee.row, entry.root = root) ∨
      ∃ rd ∈ callee.contractReads, rd.read.param = root)
    {j₀ : Nat} (at_ : callee.params.findIdx? (·.name == root) = some (j₀ + callOffset e)) :
    CallWrites.ReadApart (ctxAt tc (pr fn) b j) st cb (callActuals e) (callOffset e) j₀ := by
  obtain ⟨args, hm, listed, later⟩ := made_args called (ctxAt tc (pr fn) b j)
  obtain ⟨f', v', n', o', site', callee', ca⟩ := call_at arg hm
  have view' : viewAt prog states vm fn j = some (f', v', n', o') := ca.view
  obtain ⟨rfl, rfl, rfl, rfl⟩ : f = f' ∧ v = v' ∧ n = n' ∧ o = o' := by
    have eq := Option.some.inj (view.symm.trans view')
    simpa only [Prod.mk.injEq] using eq
  obtain rfl : site = site' := Option.some.inj (makes.symm.trans ca.makes)
  obtain rfl : callee = callee' := Option.some.inj (calls.symm.trans ca.calls)
  have at' := node_at va hb hn view
  have cut := (coarse_at limit at'.listed at'.body at'.bound makes calls).1
  rw [← at'.answers] at cut
  unfold cutCallOk eff5Check at cut
  have proves : (ctxAt tc (pr fn) b j).proves = (o.withRow f.boundary).pr := at'.proves
  have cells : (o.withRow f.boundary).tc = tc := at'.cells
  have eff := ca.effects _ _ (CallWrites.called_row called body)
  have plain : ∀ a ∈ callPaths callee site, (o.resolve a).any (Loc.plain o.tc) = true := by
    intro a ha
    rw [at'.cells]
    exact (ca.paths a ha).2
  refine ⟨fun p q => ?_, fun i p a mem ne actual l hl r hr => ?_⟩
  · rw [proves]
    exact rowApart_comm f.boundary o p q
  obtain ⟨x, hx, argx, write, resx⟩ := effect_of eff mem hl
  have write : x.access.write = true := write
  have inRow : x ∈ callAccesses callee.cutRead (site.args.map (CallArg.sparing (v.written n))) :=
    cutRead_accesses (row_accesses (substRow_sparing _ hx))
  obtain ⟨y, hy, same⟩ := ca.same (j₀ + callOffset e) (.ref a) ((listed j₀).trans actual)
  obtain ⟨paths, rfl, names, _⟩ := ref_arg same
  obtain ⟨q, hq, resq⟩ := names r hr
  have spared : (site.args.map (CallArg.sparing (v.written n)))[j₀ + callOffset e]? = some (.ref paths) := by
    rw [List.getElem?_map, hy]
    rfl
  have apart : ∀ {a' : CodePath}, (o.withRow f.boundary).disjoint a' x.access.path = true →
      ∃ m, o.resolve a' = some m ∧
        judgeLoc (ctxAt tc (pr fn) b j).tc (ctxAt tc (pr fn) b j).proves m l = .disjoint := by
    intro a' h
    obtain ⟨m, res, judged⟩ := judged_of h resx
    rw [cells] at judged
    rw [proves]
    exact ⟨m, res, judged⟩
  rcases named with ⟨entry, he, rfl⟩ | ⟨rd, hrd, rfl⟩
  · let steps := staticSteps entry.steps
    let access : CallEffect := {
      arg := j₀ + callOffset e
      declared := some steps
      access := { write := entry.cat == .writes, path := { q with steps := q.steps ++ steps } } }
    have effect : access ∈ callee.cut.substRow site.args := by
      refine mem_substRow.mpr ⟨{ entry with steps := steps }, List.mem_map.mpr ⟨entry, he, rfl⟩,
        _, at_, paths, hy, q, hq, ?_⟩
      dsimp only [access, steps]
      rw [substStep_static]
    have compared := cutRead_accesses (row_accesses (substRow_sparing (v.written n) effect))
    obtain ⟨m, res, judged⟩ := apart (effects_apart cut compared inRow
      (by rw [argx]; dsimp only [access]; omega) (by rw [write, Bool.or_true])
      (plain _ (row_path effect)) (plain _ (row_path hx)))
    have no : steps.any RStep.isBelow = false :=
      List.any_eq_false.mpr fun step hs => List.any_eq_false.mp (written.1 entry he) step
        ((List.takeWhile_sublist _).subset hs)
    obtain ⟨r', ts, named, rfl, _⟩ := appends q steps m no res
    obtain rfl := Option.some.inj (resq.symm.trans named)
    exact ⟨ts, judged⟩
  have paths_ : ∀ y ps, callee.cutRead.argument (site.args.map (CallArg.sparing (v.written n))) y = some (.ref ps) →
      ∃ p, p ∈ ps := by
    intro y ps supplied
    unfold Boundary.argument at supplied
    obtain ⟨i, _, supplied⟩ := Option.bind_eq_some_iff.mp supplied
    rw [List.getElem?_map] at supplied
    obtain ⟨z, hz, eq⟩ := Option.map_eq_some_iff.mp supplied
    obtain rfl : z = .ref ps := by
      cases z with
      | ref => exact eq
      | byValue mv => cases mv <;> cases eq
    obtain ⟨a', ha⟩ : ∃ a', args[i]? = some a' :=
      ⟨_, List.getElem?_eq_getElem (ca.count ▸ (List.getElem?_eq_some_iff.mp hz).1)⟩
    obtain ⟨z, hz', same⟩ := ca.same i a' ha
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    cases a' with
    | own l => cases l <;> cases same
    | ref p' =>
      obtain ⟨i', rfl⟩ := later i p' ha
      obtain ⟨r', hr'⟩ := located i' p' ((listed i').symm.trans ha)
      obtain ⟨_, eq, names, _⟩ := ref_arg same
      cases eq
      obtain ⟨q', hq', _⟩ := names r' hr'
      exact ⟨q', hq'⟩
  cases captured : rd.read.isCapturedLength callee.params with
  | true =>
    have entry : ({ cat := .reads, root := rd.read.param, steps := [] } : Entry) ∈ callee.cutRead.row :=
      List.mem_append_right _ (List.mem_map.mpr ⟨rd.read.param, lengths_named hrd captured, rfl⟩)
    have whole : ({ arg := j₀ + callOffset e, declared := some [],
                    access := { write := false, path := q } } : CallEffect) ∈
        callAccesses callee.cutRead (site.args.map (CallArg.sparing (v.written n))) := by
      refine List.mem_append_left _ (mem_substRow.mpr ⟨_, entry, _, at_, paths, spared, q, hq, ?_⟩)
      cases q
      simp <;> rfl
    obtain ⟨m, res, judged⟩ := apart (effects_apart cut whole inRow (by rw [argx]; dsimp only; omega)
      (by rw [write, Bool.or_true]) (plain q (ref_path hy hq)) (plain _ (row_path hx)))
    obtain rfl := Option.some.inj (resq.symm.trans res)
    refine ⟨[], ?_⟩
    have none_ : r.extend [] = r := by cases r <;> simp [Loc.extend, RPlace.extend]
    rw [none_]
    exact judged
  | false =>
    obtain ⟨_, read⟩ := footprint_mem (callee := callee.cutRead) (args := site.args.map (CallArg.sparing (v.written n)))
      (by rw [cutRead_contractReads]; exact hrd) captured at_ spared hq paths_
    obtain ⟨m, res, judged⟩ := apart (compared_apart cut (b := x) (by
      unfold comparedPairs
      dsimp only
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_, List.mem_append_left _ read, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨inRow, ?_⟩, rfl⟩⟩))
      refine bne_iff_ne.mpr ?_
      rw [argx]
      dsimp only
      omega) (by rw [write, Bool.or_true]))
    obtain ⟨r', ts, named, rfl, _⟩ := appends q _ m (kept_noSummary (written.2 rd hrd)) res
    obtain rfl := Option.some.inj (resq.symm.trans named)
    exact ⟨ts, judged⟩

/-! ## The call a node's last event makes -/

omit [TypeSys T] in
private theorem fold_state (c : Ctx T) (ok : AState T → Ev T → Bool) (evs : List (Ev T)) (z : Bool × AState T) :
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && ok acc.2 e, (evStep c acc.2 e).1)) z).2 =
      evs.foldl (fun s e => (evStep c s e).1) z.2 := by
  induction evs generalizing z with
  | nil => rfl
  | cons e evs ih => exact ih _

omit [TypeSys T] in
/-- A check of each event is one of a node's last event in the state before
it. -/
theorem last_checked {ok : Nat → Body T → Ctx T → AState T → Ev T → Bool} (all : programEvsAll tc pr bodies ok = true)
    {fn j : Nat} {b : Body T} {node : Node T} {st : AState T} {e : Ev T} (hb : bodies[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hs : ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id = some st)
    (last : node.evs.getLast? = some e) :
    ok fn b (ctxAt tc (pr fn) b j) (stateBeforeLast (ctxAt tc (pr fn) b j) st node.evs) e = true := by
  have here := evsAll_iff.mp all fn b j node st hb hn hs
  obtain ⟨evs, eq⟩ := List.getLast?_eq_some_iff.mp last
  unfold stateBeforeLast
  rw [eq] at here ⊢
  rw [List.dropLast_concat]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at here
  have second := (Bool.and_eq_true_iff.mp here).2
  rw [fold_state (ctxAt tc (pr fn) b j) (ok fn b (ctxAt tc (pr fn) b j)) evs (true, st)] at second
  exact second

/-- The call an event of a node makes in chapter 9's view: of the function
that chapter 7's callee is, by the boundary whose parameters are its body's. -/
theorem call_view (va : ViewsAgree tc pr bodies prog states vm) {fn j : Nat} {b cb : Body T} {node : Node T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) {st : AState T} {e : Ev T} (he : e ∈ node.evs)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st e = true) {fa : Nat}
    {ws : List (RPlace T)} (called : e.callee = some (fa, ws)) (body : bodies[fa]? = some cb) :
    ∃ f v n o site callee, viewAt prog states vm fn j = some (f, v, n, o) ∧ (v.node n).callSite? = some site ∧
      boundaryOf prog site.callee = some callee ∧ site.callee = vm.name fa ∧ cb.params = callee.bodyParams ∧
      (callee.params.map (·.name)).Nodup := by
  obtain ⟨args, hm, _⟩ := made_args called (ctxAt tc (pr fn) b j)
  obtain ⟨f, v, n, o, site, callee, ca⟩ := call_at arg hm
  have view : viewAt prog states vm fn j = some (f, v, n, o) := ca.view
  have makes := ca.makes
  have cl := clauses va.program
  obtain ⟨hf, hv, number, _⟩ := viewAt_some view
  have nodes := functionsAll_at cl.nodes hb hf
  try dsimp only at nodes
  rw [hv] at nodes
  have one := List.all_eq_true.mp nodes j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  try dsimp only at one
  rw [hn] at one
  have same := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp one e he)).1
  rw [← number] at same
  have name : site.callee = vm.name fa := by
    cases e with
    | call g xs ws' d tail =>
      cases tail with
      | true => simp [Ev.callee] at called
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at called
        obtain ⟨rfl, rfl⟩ := called
        cases at' : v.node n with
        | call s dests =>
          rw [at'] at same makes
          obtain rfl : s = site := Option.some.inj makes
          unfold sameNode at same
          dsimp only at same
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1).1).2
        | _ => rw [at'] at same; simp [sameNode] at same
    | update p g xs ws' =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at called
      obtain ⟨rfl, rfl⟩ := called
      cases at' : v.node n with
      | call s dests =>
        rw [at'] at same makes
        obtain rfl : s = site := Option.some.inj makes
        unfold sameNode at same
        dsimp only at same
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp same).1
      | _ => rw [at'] at same; simp [sameNode] at same
    | _ => simp [Ev.callee] at called
  have calls := ca.calls
  rw [name] at calls
  unfold boundaryOf at calls
  obtain ⟨g, hg, eq⟩ := Option.map_eq_some_iff.mp calls
  have sig := functionsAll_at cl.signatures body hg
  try dsimp only at sig
  have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1
  rw [eq] at both
  exact ⟨f, v, n, o, site, callee, view, ca.makes, ca.calls, name, of_decide_eq_true both.2, of_decide_eq_true both.1⟩

end ViewsProof
end Kernel
