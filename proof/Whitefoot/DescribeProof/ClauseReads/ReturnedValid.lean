module

public import Whitefoot.DescribeProof.ClauseReads.Replaced
public import Whitefoot.DescribeProof.ClauseReads.Begins
public import Whitefoot.DescribeProof.ClauseReads.OwedReads
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd

/-!
# The references a function's postconditions read, where it returned (part L8)

An obligation of a function's end reads through a parameter only where the
function's contract does, or an invariant its referent carries
(`owed_read_named`). The activation that returned was begun by a call, by the
start of the program, by a started call or by a transfer (`began`). A started
call passes values alone. The others bind each reference parameter twice, once under its
entry name, which the activation never binds again, and what the maker checked
keeps every place the activation may write apart from what the reference needs:
EFF-5 compares the arguments at ordinary calls and at transfers before
scope exits (`call_sides`, `tail_read_apart`). The implementation
establishes at the start (`DescribePremises.entryReads`). So chapter 7 gives
that the reference is valid when the activation returned and that its place
holds a value, as the activation began and at its return
(`CallWrites.ReadyArgs.returned`), and the store of an activation's entry is that of
the machine it began in (`entry_begins`).

`returnedReferencesValid` is `ReturnedReferencesValid`.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open DescribeProof DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- **A read an exit's obligation makes through a reference parameter is one of
the contract reads of chapter 9's boundary through it.** -/
theorem owed_read_named (h : StaticPremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entered : (R.stateParams src).entry f = some sig)
    {boundary : Boundary R.BodyTy R.Clause} (of_f : boundaryOf (R.functions src) f.name = some boundary)
    {o : Obligation} (owed : R.OwedAtEnd src sig o) {t : Term} (ht : t ∈ o.rootReads) {x : String} {atEntry : Bool}
    (through : t.throughParameter? = some (x, atEntry))
    (apart : ∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x)
    {p : BoundaryParam R.BodyTy} (hp : p ∈ boundary.params) (mode : p.mode ≠ .owned) (named : p.name = x) :
    letI := R.bodyTypes src; ∃ rd ∈ boundary.contractReads, rd.read.param = x := by
  letI := R.bodyTypes src
  obtain ⟨tyOf, reading⟩ := h.callsRead
  obtain ⟨sig', entered', agree, agreed⟩ := stateCallsAgree h.reads reading hf of_f
  obtain rfl := Option.some.inj (entered.symm.trans entered')
  rcases owed with ⟨ex, variantOf, owed⟩ | ⟨q, pt, before, info, after, into, callee, _, owed⟩
  · obtain ⟨u, read, root⟩ := ClauseRoots.owed_read_used owed ht through apart
    have path : (ReadUse.tokens (R.setting src) (formalReads (R.setting src) sig x) false u) ∈
        sig.contractPaths x := by
      unfold EntrySig.contractPaths
      exact List.mem_append_right _ (List.mem_map.2 ⟨u, read, rfl⟩)
    have path := agree.contract p hp mode _ (by rw [named]; exact path)
    rw [named] at path
    exact contract_named path
  · obtain ⟨c, hs, u, hu, root, selects⟩ := ClauseRoots.owed_invariant_used owed ht through
    obtain ⟨decl, declared, contract, ctx, -⟩ := continuation_declared h.reads into
    obtain ⟨sig', entered', fn, _⟩ := h.reads.entry f hf
    obtain rfl := Option.some.inj (entered.symm.trans entered')
    rw [callee, fn] at declared
    -- The point the call is made at has a state, in which its clauses are formed.
    have listed := into_listed into fun eq => by cases eq
    obtain ⟨st, state⟩ := accepted_stated R src h.accepts h.reads pt
      (table_fed R src h.accepts h.reads _ listed pt (List.mem_singleton.2 rfl))
    have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
      fun x ty k h' => (h.reads.constants x ty k h').1
    obtain ⟨rd, hrd, at_⟩ := return_read_named h.laws plain
      (returnShape_of (continuation_formed code into state))
      (agreed decl declared (entry_formed h.reads code hf entered)) contract ctx hs hu selects hp mode
      (named.trans root.symm)
    exact ⟨rd, hrd, at_.trans root⟩

/-- What a returned activation gives of a reference parameter its function's
exits read through, from how it began and what its maker checked. -/
private theorem returned_of (h : StaticPremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    {W : CallWrites.Ongoing (w.realized src env start received).run} {n₁ n : Machine SourcePt} {before store : Store}
    {args : List (String × Held)} {rt : Root → Option R.BodyTy} (begun : CallWrites.ReadyArgs W n₁ before args)
    (checked : CallWrites.Checked W before args rt) {under : Strand SourcePt} {k : Frame SourcePt}
    {evs : List RowEvent} {rs : List Owned}
    (path : ReachesAbove (w.realized src env start received).code (w.realized src env start received).env W.call.strand
      W.call.depth n₁ n) (reach : (w.realized src env start received).run.Reached n)
    (running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env n
      W.call.strand under k)
    (res : (w.realized src env start received).result n under k = .ok store evs (.ret rs)) (ours : k.act = W.call.act)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (name : k.point.fn = f.name) {sig : EntrySig (R.setting src)}
    (entered : (R.stateParams src).entry f = some sig) {o : Obligation} (owed : R.OwedAtEnd src sig o) {t : Term}
    (ht : t ∈ o.rootReads) {x : String} {atEntry : Bool} (through : t.throughParameter? = some (x, atEntry))
    (param : x ∈ sig.params.map (·.1))
    (apart : ∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x)
    (reads : letI := R.bodyTypes src; ∀ boundary, boundaryOf (R.functions src) (w.views.name W.call.fn) = some boundary →
      ∀ (i : Nat) (p : BoundaryParam R.BodyTy), boundary.params[i]? = some p → p.mode ≠ .owned →
        ∀ rd ∈ boundary.contractReads, rd.read.param = p.name →
          ∀ u ts, (entryName p.name, u) ∈ args → u.targets = some ts → ∀ c, W.chosen c →
            (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ u.support.places, c.covers q = false)
    {held : Held} (root : n₁.store.root? (.binding k.act x) = some held) (refers : ∀ a, held ≠ .owned a) :
    refValid (n.afterRow W.call.strand store evs).trace (.binding k.act (entryName x)) = true ∧
      ∀ q ks, held = .ref q ks → (n₁.store.get? q).isSome = true ∧ (store.get? q).isSome = true := by
  letI := R.bodyTypes src
  have path := (Realized.run_passesAbove (R := w.realized src env start received)).mpr path
  have running := (Realized.run_running (R := w.realized src env start received)).mpr running
  -- The function the activation runs, in the three views.
  have body : (R.bodies src)[W.call.fn]? = some W.body := begun.under.body
  obtain ⟨j, point⟩ := begun.point path reach running res ours
  have fname : f.name = w.views.name W.call.fn := (h.callees.functions k.point W.call.fn j point).source f hf name
  obtain ⟨boundary, of_name, params, _⟩ := ViewsProof.body_view h.ownership.views.agree body
  have of_f : boundaryOf (R.functions src) f.name = some boundary := by
    rw [fname]
    exact of_name
  obtain ⟨tyOf, reading⟩ := h.callsRead
  obtain ⟨sig', entered', agree, _⟩ := stateCallsAgree h.reads reading hf of_f
  obtain rfl := Option.some.inj (entered.symm.trans entered')
  rw [agree.params] at param
  obtain ⟨p, hp, pname⟩ := List.mem_map.1 param
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  -- It holds a reference, so its parameter is one.
  have inBody : (x, p.type, if p.mode == .owned then BindMode.own else .ref) ∈ W.body.params := by
    rw [params]
    exact List.mem_map.2 ⟨p, hp, by rw [pname]⟩
  rw [ours] at root
  have byRef := begun.reference checked inBody root refers
  have mode : p.mode ≠ .owned := by
    intro eq
    simp [eq] at byRef
  rw [byRef] at inBody
  obtain ⟨rd, hrd, at_root⟩ := owed_read_named h.static code hf entered of_f owed ht through apart hp mode pname
  exact begun.returned checked path reach running res ours inBody root
    fun u ts given targets => reads boundary of_name i p hi mode rd hrd (at_root.trans pname.symm) u ts
      (by rw [pname]; exact given) targets

/-- What EFF-5 compared where a transfer's row ran: each place the new activation's
own row writes lies apart from what a reference parameter that a contract clause
reads through selects and depends on. -/
theorem transfer_read_apart (h : StaticPremises w permits src env start received) {made : Machine SourcePt}
    (reached : (w.realized src env start received).run.Reached made)
    (agreed : (w.realized src env start received).run.AgreedRun made) {s : StrandId} {st : Strand SourcePt}
    {old : Frame SourcePt} {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent}
    {entry : SourcePt} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (row : RanRow (w.realized src env start received).code made s st old callers store events (.tail entry args rel))
    {fn : Nat} {b : Body R.BodyTy} (point : w.nodeOf entry = some (fn, 0)) (caller : (R.bodies src)[fn]? = some b) :
    letI := R.bodyTypes src
    ∀ boundary, boundaryOf (R.functions src) (w.views.name fn) = some boundary →
      ∀ (i : Nat) (p : BoundaryParam R.BodyTy), boundary.params[i]? = some p → p.mode ≠ .owned →
        ∀ rd ∈ boundary.contractReads, rd.read.param = p.name →
          ∀ u ts, (entryName p.name, u) ∈ args → u.targets = some ts → ∀ c,
            (∃ e ∈ b.row, e.cat = .writes ∧ ∃ h, (entryName e.path.param, h) ∈ args ∧
              c ∈ heldRowPlaces e.path (some h)) →
            (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ u.support.places, c.covers q = false := by
  letI := R.bodyTypes src
  rintro boundary named i p hi mode' rd hrd eq u ts given targets c ⟨e, inRow, cat, a₀, copied, hc⟩
  let A := w.realized src env start received
  obtain ⟨live₀, z, here, _, empty, run, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans here)
  have running₀ : A.run.Running made s st old :=
    ⟨⟨reached.2.2.1, rfl, Realized.run_calm⟩, live₀, row.found, empty, run, callers, row.frames⟩
  have result : A.run.result made st old = .ok store events (.tail entry args rel) := row.ran
  obtain ⟨fn₀, j, b₀, node, a, out, at'⟩ := SharesKept.at_of reached running₀ result
  let d := SharesKept.contextOf reached agreed running₀ row.frames result at'
  have enter : A.run.nodeOf entry = some (fn₀, 0) := TailSteps.enters (d := d) rfl
  have efn : fn₀ = fn := (Prod.mk.inj (Option.some.inj (enter.symm.trans point))).1
  subst fn₀
  have eb : b₀ = b := Option.some.inj (at'.body.symm.trans caller)
  subst b₀
  have va := h.ownership.views.agree
  obtain ⟨boundary', named', params, distinct⟩ := ViewsProof.body_view va caller
  have ebound : boundary' = boundary := Option.some.inj (named'.symm.trans named)
  subst boundary'
  have byRef : b.params[i]? = some (p.name, p.type, .ref) := by
    rw [params]
    unfold Boundary.bodyParams
    rw [List.getElem?_map, hi]
    simp [mode']
  refine CallWrites.tail_apart d rfl byRef given targets ?_ e inRow cat a₀ copied c hc
  intro pre post ws dest actual splitAt located
  have arg := ReleaseOwners.check_at (R := A.run) _ (ViewsProof.clauses va.program).arguments
    at'.body at'.atNode at'.state splitAt
  have atCall : Ev.call fn actual ws dest true ∈ node.evs := by
    change node.evs = pre ++ Ev.call fn actual ws dest true :: post at splitAt
    rw [splitAt]
    simp
  have idx := found_at (f := fun q : BoundaryParam R.BodyTy => q.name) distinct hi
  have calls : boundaryOf (R.functions src) (w.views.name fn) = some boundary := named
  obtain ⟨g₉, hg, beq⟩ := Option.map_eq_some_iff.1 calls
  rw [(d.capturePositions pre).2.2.1] at located ⊢
  exact ViewsProof.tail_read_apart va h.ownership.views.calls caller at'.atNode atCall arg calls
    (fun _ _ _ _ view => by
      obtain ⟨_, _, _, o_eq⟩ := ViewsProof.viewAt_some view
      rw [o_eq]
      exact h.paths.appended _ _)
    (beq ▸ h.summaries g₉ (ViewsProof.fn_name hg).1) located hrd (by rw [eq]; exact idx)

/-- Each reference parameter a returned function's exits read through is valid
where it returned, and its place holds a value in the store the read selects. -/
theorem returned_valid {m : Machine SourcePt} (h : LandsAt w permits src env start received m)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src)) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) :
    ReturnedReferenceValid R src env start m prior := by
  intro s under n later k rs atEnd returns _ q sig into same o owed t ht x atEntry through param apart p held place
    value refers
  have ex' := execution_suffix _ n later ex (returns.before.trans (List.suffix_cons m prior))
  have runsₙ := h.earlier ex returns.before
  have reach := runsₙ.reaches
  have ownedₙ := runsₙ.source
  obtain ⟨live, y, found, _, pending, mode, rest, frames⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans found)
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env n s under
      k := ⟨reach, live, found, pending, mode, rest, frames⟩
  obtain ⟨store, evs, res, rfl⟩ := returns.row
  obtain ⟨f, hf, name, entered⟩ := entry_declared h.reads into
  have name : k.point.fn = f.name := same.symm.trans name
  -- The parameter is read at the activation's own binding.
  have own : referentBinding x = none := by
    obtain ⟨sig', entered', _, params, _⟩ := h.reads.entry f hf
    obtain rfl := Option.some.inj (entered.symm.trans entered')
    exact (FormsProof.params_own h.reads hf x (params ▸ param)).1
  obtain rfl : Place.binding k.act x = p := by
    have here : (R.reading src n later s k).place x = some (Place.binding k.readAct x) := by
      show placesAt _ _ _ _ x = _
      unfold placesAt
      rw [own]
    rw [Others.read_ready runsₙ.toLandsAt returns.ready] at here
    exact Option.some.inj (here.symm.trans place)
  suffices core : ∃ n₁ : Machine SourcePt, (R.reading src n later s k).entry = n₁.store ∧
      (n₁.store.root? (.binding k.act x) = some held →
        refValid (n.afterRow s store evs).trace (.binding k.act (entryName x)) = true ∧
          ∀ q ks, held = .ref q ks → (n₁.store.get? q).isSome = true ∧ (store.get? q).isSome = true) by
    obtain ⟨n₁, entry, core⟩ := core
    rw [entry] at value
    obtain ⟨valid, there⟩ := core ((Store.get?_root _ _).symm.trans value)
    refine ⟨(h.validity _ _).1.trans valid, fun q ks eq => ?_⟩
    rw [entry, Machine.afterRow_store]
    cases atEntry with
    | true => simpa using (there q ks eq).1
    | false => simpa using (there q ks eq).2
  have all : ∀ k l, (k :: l) <:+ (n :: later) → (w.realized src env start received).run.Reached k ∧
      (w.realized src env start received).run.AgreedRun k := fun k l sub =>
    (runsₙ.suffix ex' sub).owned
  have origin := began (R := w.realized src env start received) later n ex'
    (fun _ _ sub => never_overlaps (runsₙ.toLandsAt.earlier ex' sub)) all live found (pre := []) frames
  have origin := origin.resolve_right (fun wait => wait.2.1 pending)
  cases origin with
  | started begins owned =>
    refine ⟨_, entry_begins runsₙ.toLandsAt ex' returns.ready begins, fun root => ?_⟩
    obtain ⟨a, eq⟩ := owned x held root
    exact absurd eq (refers a)
  | first begins strand act depth path =>
    refine ⟨_, entry_begins runsₙ.toLandsAt ex' returns.ready begins, fun root => ?_⟩
    subst strand
    rw [depth] at path
    have reach₀ := ownedₙ.earlier (Realized.run_at.mpr (.refl _)) (Realized.run_passes.mpr reach)
    obtain ⟨b, body, _⟩ := reach₀.2.2.2.2.2
    exact returned_of h.static code (CallWrites.start_begun reach₀ body).ready (CallWrites.start_checked reach₀ body) path ownedₙ
      running res act hf name entered owed ht through param apart
      (fun boundary of_name _ p _ _ rd hrd eq u ts given targets place chosen =>
        h.entryReads b body boundary of_name rd hrd u ts (by rw [eq]; exact given) targets place chosen)
      root refers
  | @replaced n₁ earlier y g below sub cleared ready stack strand act depth path =>
    subst s
    rw [depth] at path
    have atReady := runsₙ.suffix ex' sub
    have ex₁ := execution_suffix _ n₁ earlier ex' sub
    obtain ⟨begins, made, older, st, old, callers, before, events, args, rel, rest₁, fn, b,
      left, row, _, frames₁, body, point, begun, checked⟩ := clearing_checked atReady ex₁ cleared ready
    have erest : rest₁ = below := (List.cons.inj (frames₁.symm.trans stack)).2
    subst rest₁
    have first : Begins (n :: later) y.id k.act n₁ earlier :=
      ⟨begins.sub.trans sub, ⟨g, ready, act.symm⟩, by rw [act]; exact begins.first⟩
    refine ⟨_, entry_begins runsₙ.toLandsAt ex' returns.ready first, fun root => ?_⟩
    refine returned_of h.static code begun checked path ownedₙ running res act hf name entered owed ht through
      param apart (fun boundary named i p hi mode' rd hrd eq u ts given targets c chosen => ?_) root refers
    have madeAt := atReady.toLandsAt.earlier ex₁ left
    exact transfer_read_apart h.static madeAt.source madeAt.owned.2 row point body boundary named i p hi mode' rd hrd
      eq u ts given targets c (checked.writes c chosen)
  | called begins from_ pending₀ mode₀ stack row act depth path =>
    refine ⟨_, entry_begins runsₙ.toLandsAt ex' returns.ready begins, fun root => ?_⟩
    rw [depth] at path
    obtain ⟨fn, j, b, node, e, fa, ws, cb, boundary, point, caller, atNode, last, called, _, body, _, of_name, params,
      compared⟩ := call_sides h.static from_.1 from_.2.2.2.2.2.1
        (Realized.run_running.mp (SharesKept.running_of from_ pending₀ mode₀ stack)) stack row
    obtain ⟨pos, begun, checked, clear⟩ :=
      CallWrites.call_checked from_ (ownedₙ.earlier from_.next_reached.2.2.1
        (CallScope.reaches_of_above (Realized.run_passesAbove.mpr path)))
        pending₀ mode₀ stack row point caller atNode last called body
    refine returned_of h.static code begun.ready checked path ownedₙ running res act hf name entered owed ht through param apart
      (fun boundary' of' i' p' hi mode' rd hrd eq u ts given targets => ?_) root refers
    obtain rfl := Option.some.inj (of_name.symm.trans of')
    obtain ⟨i, position, read⟩ := compared i' p' hi mode' rd hrd eq
    subst position
    refine (clear (x := p'.name) (t := p'.type) ?_ given targets read).2
    rw [params]
    unfold Boundary.bodyParams
    rw [List.getElem?_map, hi]
    simp [mode']

end ClauseReads

/-- **The references a function's postconditions read are valid** in the machine
after its last row, that of the activation the program starts with too. -/
theorem returnedReferencesValid : ReturnedReferencesValid := by
  intro _ formed _ _ _ _ _ R w permits src env start received h free m prior so
  exact ClauseReads.returned_valid (h.lands free so.execution) (formed R src h.accepts h.reads) so.execution

end Kernel
