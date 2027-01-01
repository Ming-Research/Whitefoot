module

public import Whitefoot.DescribeProof.ClauseReads.RootsJudged
public import Whitefoot.DescribeProof.Since
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.ExitHoldBase
public import Whitefoot.OwnProofs.ExitQueue
public import Whitefoot.OwnProofs.RowKeySets

/-!
# A read judged where a row ends scopes (part L8, #2028)

A relation at the end of a block is judged after the events of the node the
edge comes from, before its scope exit, with the innermost scopes ended
(`ReadAfter`). The row has made all its accesses there: the exit makes none, and
what it ends and leaves to release its strand does later. The moment the
arrivals are compared with has the consumptions of those releases whose
bindings the edge's end still has (`Reader.leftView`).

None of them touches what the relation reads (`stands_left`).

- A release a row leaves is of a machine name or of an own-mode binding that is
  dead after the node's events (`ExitHistory.scope_dead`). One of a binding the
  exit ends is not among those the moment has, so each of those was dead before
  the exit too.
- A binding the judgment lets a relation read is live there, or a reference
  variable with a valid holder. What such a reference selects or depends on is
  rooted, within the activation, at a target or a selector of its holder
  (`boundary_tracks`), and the roots of those are live
  (`LiveTargets.TargetsLive`, `LiveSelectors.SelectorsLive`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

open RowBoundary ExitFacts ExitHistory OtherSteps

/-! ## The state a relation is judged in -/

section Judged

variable {Ty : Type}

/-- The holder is not of the binding `y`, and none of its locations is rooted
there. -/
def Misses (h : Holder Ty) (y : String) : Prop :=
  h.name ≠ y ∧ (∀ l ∈ h.targets, l.root ≠ .binding y) ∧ ∀ k ∈ h.dependencies, k.selector.root ≠ .binding y

variable [DecidableEq Ty]

/-- What a binding usable where a relation is judged was before the scopes that
end first: an own-mode one was live, and a reference variable had a valid holder
that has nothing to do with a binding of those scopes. -/
theorem usable_apart {c : Ctx Ty} {b : Body Ty} {a : AState Ty} {evs : List (Ev Ty)} {r : ClauseRead Ty} {x : String}
    (h : Usable b (clauseState c a evs r) x) :
    (b.isOwn x = true ∧ x ∈ ((evs.take r.after).foldl (fun s e => (evStep c s e).1) a).live) ∨
      (b.isRef x = true ∧ ∃ g ∈ ((evs.take r.after).foldl (fun s e => (evStep c s e).1) a).holders,
        g.name = x ∧ g.invalid = none ∧
        ∀ scopes, evs[r.after]? = some (.scopeExit scopes) → ∀ y ∈ (scopes.take r.left).flatten, Misses g y) := by
  unfold clauseState at h
  dsimp only at h
  split at h
  · rename_i n scopes left at'
    rcases h with ⟨own, live⟩ | ⟨ref, g, mem, name, valid⟩
    · exact .inl ⟨own, scopeExit_live live⟩
    · refine .inr ⟨ref, g, scopeExit_holder mem valid, name, valid, fun scopes' here y hy => ?_⟩
      obtain rfl := Ev.scopeExit.inj (Option.some.inj (at'.symm.trans here))
      rw [left] at hy
      exact misses_scope _ _ _ hy mem valid
  · rename_i other
    rcases h with ⟨own, live⟩ | ⟨ref, g, mem, name, valid⟩
    · exact .inl ⟨own, live⟩
    · refine .inr ⟨ref, g, mem, name, valid, fun scopes here y hy => ?_⟩
      cases left : r.left with
      | zero =>
        rw [left] at hy
        simp at hy
      | succ n => exact (other n scopes left here).elim

end Judged

/-! ## What a reference selects at an event boundary -/

section Tracks

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every root the selection of a location reaches is compatible with the
location, the base of an empty range included, unless it is of a frozen value. -/
theorem located_root {tc : TypeCells Ty} {v : Valuation} {s : Store} {act : ActId} {l : Loc Ty} {ts : List Place}
    {base : Option RunBase} (outside : passedRefsOutside s act = true) (resolved : Joins.Resolved l)
    (holds : locHolds tc v s act l ts base = true) {r : Root} (sel : ExitHistory.Selects ts base r)
    (ordinary : r.isFrozen = false) : RootOK act l.root r := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  have place : ∀ q : Place, Joins.Under (rootSel s act l.known.root) q → RootOK act l.known.root q.root := by
    intro q under
    obtain ⟨z, hz, cover⟩ := under.reach
    rw [(ov_covers_iff.mp cover).1]
    exact ov_root_ok outside _ z hz
  have ok : RootOK act l.known.root r := by
    rcases sel with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
    · rw [← eq]
      exact place q (atRoot.1 q hq (by rw [eq]; exact ordinary))
    · rw [← eq]
      rcases atRoot.2 q hq (by rw [eq]; exact ordinary) with under | ⟨_, es, elems, hp, _⟩
      · exact place _ under
      · rw [← hp]
        exact RowComparison.root_base outside _ elems
  rwa [Joins.known_root] at ok

/-- Where a row has made its last access, what a reference valid at the event
boundary selects or depends on in the activation is rooted at a target or a
selector of its holder. -/
theorem boundary_tracks (d : RowDone C P Ty) {pre : List (Ev Ty)} {prior : List RowEvent}
    (cut : d.boundary pre d.store prior) (noBegin : ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard) :
    Tracks d.store d.f.act (d.captures pre).input := by
  intro h mem valid y points
  obtain ⟨held, ts, root, targets, sel⟩ := points
  have outside : passedRefsOutside d.store d.f.act = true :=
    (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1
  rcases sel with sel | ⟨q, hq, eq⟩
  · obtain ⟨w, chosen, _⟩ := (boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext)
      (RowShape.endShaped d) _ pre d.store prior rfl cut).holds cut mem valid
    obtain rfl : w.held = held := Option.some.inj (chosen.root.symm.trans root)
    obtain rfl : w.targets = ts := Option.some.inj (chosen.places.symm.trans targets)
    have good := RowEdit.prefix_good (d := d.toRowRun) cut.1
    exact .inl ⟨w.loc, chosen.member,
      RootOK.local (located_root outside (good.holders.paths h mem w.loc chosen.member).known chosen.selection sel rfl)⟩
  · obtain ⟨G, shared⟩ := d.shared
    rcases FrozenBindings.KeysOf.cases (RowKeySets.boundaries_keyed d.toRowContext.toInput shared noBegin pre d.store prior cut
        h mem valid held root) hq with frozen | entry | ⟨k, hk, _, v, _, reads⟩
    · rw [eq] at frozen
      cases frozen
    · have out := (shared.2.2 q entry).1
      simp [outsideAct, eq] at out
    · unfold Loc.selectsKey at reads
      simp only [Bool.and_eq_true] at reads
      have here : k.root = .binding y := by
        refine RowHeldFit.local_root outside (fun s hs ref => ?_) reads.2.1.1 (List.mem_singleton_self q) eq
        have one := List.all_eq_true.mp reads.1.1 s hs
        rw [ref] at one
        cases one
      unfold Holder.supports at hk
      rcases List.mem_append.mp hk with key | handle
      · obtain ⟨dep, mem, rfl⟩ := List.mem_map.mp key
        exact .inr ⟨dep, mem, here⟩
      obtain ⟨l, mem, part⟩ := List.mem_filterMap.mp handle
      have atRoot := (RowKept.root_known l).trans ((Loc.handle_root part).symm.trans
        ((RowKept.root_known k).symm.trans here))
      rcases List.mem_append.mp mem with target | key
      · exact .inl ⟨l, target, atRoot⟩
      obtain ⟨dep, hdep, rfl⟩ := List.mem_map.mp key
      exact .inr ⟨dep, hdep, atRoot⟩

/-- At an event boundary each target and each selector of a valid holder is
rooted, within the activation, at a live binding, and each live binding is an
own-mode one. -/
theorem boundary_live (d : RowRun C P Ty) {pre : List (Ev Ty)} (within : pre <+: d.node.evs) :
    RowOwners.RInv d.context (d.captures pre).input ∧ LiveSelectors.SelectorsLive (d.captures pre).input := by
  obtain ⟨entry, ok⟩ := RowOwners.row_facts d
  have formed : ∀ e ∈ pre, RowOwners.EvOk d.context d.R.prog d.fn e := fun e he => ok e (within.subset he)
  rw [(d.capturePositions pre).2.2.1]
  refine ⟨entry.events formed, ?_⟩
  obtain ⟨acc, form, _, typed, _⟩ := d.reached.1
  have inside := (List.getElem?_eq_some_iff.mp d.atWhole).1
  obtain ⟨_, pass⟩ := Joins.final_pass acc form d.body
  have nodes : LiveTargets.NodesFormed d.R.tc (d.R.pr d.fn) d.R.prog d.fn d.b := by
    intro k hk e he
    obtain ⟨n, at'⟩ : ∃ n, d.b.nodes[k]? = some n := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [at', Option.getD_some] at he
    have node := Creation.formed_at form d.body (pass.atNode hk).before at'
    have types := callsTyped_at typed d.body (List.mem_of_getElem? at') he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at node
    exact ⟨node.1.2 e he, node.1.1.1.1.1.2 e he, types.1⟩
  have keys := (LiveSelectors.pass_selectors_live pass form d.body nodes d.j inside).1
  rw [Option.some.inj (Option.some.inj ((pass.atNode inside).before.symm.trans
    (Realized.ins_of_stateAt d.body d.state)))] at keys
  exact keys.events entry.targets d.context pre fun e he => (formed e he).formed

end Tracks

/-! ## Events that leave a reference valid -/

/-- A consumption ends no reference that neither selects nor depends on
anything in its root. -/
theorem spares_consume {r : Root} {ts : List Place} {base : RefSupport} {e : Event} {p : Place}
    (kind : e.kind = .access { kind := .consume, place := p }) (away : rootsOf ts base (· ≠ p.root)) :
    OtherSteps.Spares r ts base e := by
  intro ev hev
  have eq : some (InvEv.consume p) = some ev := by
    rw [← hev]
    simp [invEvOf, kind]
  cases eq
  have apart : ∀ q : Place, q.root ≠ p.root → p.covers q = false := by
    intro q ne
    cases over : p.covers q with
    | false => rfl
    | true => exact (ne (ov_covers_iff.mp over).1).elim
  refine ⟨List.any_eq_false.mpr fun q hq hit => ?_, ?_, rfl⟩
  · have hit : p.covers q = true := hit
    rw [apart q (away.1 q hq)] at hit
    cases hit
  · show base.places.any (rangePathEnds (.consume p)) = false
    refine List.any_eq_false.mpr fun q hq hit => ?_
    have hit : p.covers q = true := hit
    rw [apart q (away.2 q hq)] at hit
    cases hit

/-- The end of scopes ends no reference held elsewhere that neither selects nor
depends on anything there. -/
theorem spares_ends {r : Root} {ts : List Place} {base : RefSupport} {e : Event} {ends : List Root}
    (kind : e.kind = .scopeEnd ends) (self : r ∉ ends) (away : rootsOf ts base (· ∉ ends)) :
    OtherSteps.Spares r ts base e := by
  intro ev hev
  have eq : some (InvEv.scopeEnd ends) = some ev := by
    rw [← hev]
    simp [invEvOf, kind]
  cases eq
  obtain ⟨places, support⟩ := ScopeExit.scopeEnd_misses away
  exact ⟨places, support, by simpa using self⟩

/-! ## The moment of a row that ends scopes -/

section Left

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A row that ends scopes, or goes on with releases, begins no atomic
statement. -/
theorem exit_begins_none (d : RowDone C P Ty) {gone : List String} {rel : List (Place × (Owned → List ObjId))}
    {next : P} (ctl : d.ctl = .scopeExit gone rel next) :
    ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
  rintro e he n p guard rfl
  have only := d.toRowRun.atomic_only he
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true, ctl] at acts
  have control := acts.2
  rw [only] at control
  unfold controlMatches at control
  generalize nodeReleases d.context d.input [Ev.atomicBegin n p guard] = pair at control
  obtain ⟨rels, ends⟩ := pair
  simp [Ev.goesOn, Ev.endsStep] at control

/-- What a relation at the end of a block reads stands at the moment of the row
that ends the block: in the store without the places of the releases `G` leaves
to the edge, and in the trace with their consumptions and the end of the
bindings `E`.

- `split`: the row's node ends `scopes` after the events `pre`, or ends none.
- `usable`: the binding is live after `pre`, or a reference variable whose
  holder there has nothing to do with a binding of `E`. -/
theorem stands_left (d : RowDone C P Ty) {gone : List String} {rel : List (Place × (Owned → List ObjId))} {next : P}
    (ctl : d.ctl = .scopeExit gone rel next) {pre : List (Ev Ty)} {scopes : List (List String)}
    (split : d.node.evs = pre ++ [.scopeExit scopes] ∨ (d.node.evs = pre ∧ scopes = [])) {G E : List Root}
    (left : ∀ y ∈ scopes.flatten, Root.binding d.f.act y ∈ G) (own : ∀ e ∈ E, ∃ y, e = .binding d.f.act y)
    {x : String}
    (usable : (d.b.isOwn x = true ∧ x ∈ (pre.foldl (fun s e => (evStep d.context s e).1) d.input).live) ∨
      (d.b.isRef x = true ∧ ∃ g ∈ (pre.foldl (fun s e => (evStep d.context s e).1) d.input).holders,
        g.name = x ∧ g.invalid = none ∧ ∀ y, Root.binding d.f.act y ∈ E → Misses g y)) :
    Stands (d.store.emptied ((RowEvent.accesses (owedConsumes d.st.reach G rel)).map (·.place)))
      ((d.m.afterRow d.strand d.store (d.events ++ owedConsumes d.st.reach G rel)).trace.push
        ⟨[], .scopeEnd E, [], false⟩) d.b d.f.act x := by
  have cut : d.boundary pre d.store d.events := by
    rcases split with ends | ⟨all, _⟩
    · exact boundary_before_exit d.toRowRun ends
    · rw [← all]
      exact d.finalBoundary
  have noBegin := exit_begins_none d ctl
  have holes : boundaryHoles d.toRowContext.toInput pre = [] := by
    unfold boundaryHoles
    rw [ctl]
    simp [Control.pendingDest]
  have state : (d.captures pre).input = pre.foldl (fun s e => (evStep d.context s e).1) d.input :=
    (d.toRowRun.capturePositions pre).2.2.1
  obtain ⟨inv, keys⟩ := boundary_live d.toRowRun cut.1
  have ran := d.toRowWhole.ran
  rw [ctl] at ran
  -- A binding the exit does not end is live after the node's events if it was before the exit.
  have stays : ∀ y ∈ (d.captures pre).input.live, y ∉ scopes.flatten →
      y ∈ (d.node.evs.foldl (fun s e => (evStep d.context s e).1) d.input).live := by
    intro y live out
    rw [state] at live
    rcases split with ends | ⟨all, _⟩
    · rw [ends, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact List.mem_filter.mpr ⟨live, by simpa using out⟩
    · rw [all]
      exact live
  have straight : d.st.reach.redirect = [] := Hold.reach_redirect_nil _
    (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1 d.running.2.2.1).1
  have owed : ∀ e ∈ owedConsumes d.st.reach G rel, ∃ (p : Place) (y : String),
      e = .access { kind := .consume, place := p } none ∧ p.root = .binding d.f.act y ∧
        y ∉ (d.captures pre).input.live ∧ d.b.isRef y = false := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    obtain ⟨hz, out⟩ := List.mem_filter.mp hz
    obtain ⟨y, root, what⟩ := scope_dead d.reached d.running ran d.point d.body d.atNode d.state z hz
    have away : y ∉ scopes.flatten := by
      intro inn
      rw [root, List.contains_iff_mem.mpr (left y inn)] at out
      cases out
    refine ⟨z.1, y, ?_, root, fun live => ?_, ?_⟩
    · rw [straight]
      rfl
    · have mine := inv.own y live
      have decl : (d.b.decl? y).isSome = true := by
        have mine : d.b.isOwn y = true := mine
        cases there : d.b.decl? y <;> simp [Body.isOwn, there] at mine ⊢
      exact (what decl).2 (stays y live away)
    · cases ref : d.b.isRef y with
      | false => rfl
      | true =>
        have decl : (d.b.decl? y).isSome = true := by
          cases there : d.b.decl? y <;> simp [Body.isRef, there] at ref ⊢
        have mine := (what decl).1
        cases there : d.b.decl? y with
        | none => simp [Body.isRef, there] at ref
        | some z =>
          obtain ⟨t, mode⟩ := z
          cases mode <;> simp [Body.isRef, Body.isOwn, there] at ref mine
  have emptied : ∀ {y : String}, (y ∈ (d.captures pre).input.live ∨ d.b.isRef y = true) →
      RootAlike (d.store.root? (.binding d.f.act y))
        ((d.store.emptied ((RowEvent.accesses (owedConsumes d.st.reach G rel)).map (·.place))).root?
          (.binding d.f.act y)) := by
    intro y kept
    refine emptied_alike _ d.store fun p hp whole => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp ha
    obtain ⟨p, z, rfl, root, dead, noRef⟩ := owed e he
    obtain rfl := Option.some.inj eq
    have whole : p = ⟨.binding d.f.act y, []⟩ := whole
    rw [whole] at root
    obtain rfl := (Root.binding.inj root).2
    rcases kept with live | ref
    · exact dead live
    · rw [ref] at noRef
      cases noRef
  have sound := boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext) (RowShape.endShaped d)
    _ pre d.store d.events rfl cut
  rcases usable with ⟨mine, live⟩ | ⟨ref, g, mem, rfl, valid, apart⟩
  · rw [← state] at live
    have fit := sound.shaped.1
    rw [holes] at fit
    obtain ⟨v, there⟩ := owned_root fit mine live
    have alike := emptied (.inl live)
    rw [there] at alike
    rcases alike with same | ⟨_, now⟩
    · exact .inl ⟨mine, v, same.symm⟩
    · exact .inl ⟨mine, now⟩
  · rw [← state] at mem
    obtain ⟨w, chosen, _⟩ := sound.holds cut mem valid
    have tracks := boundary_tracks d cut noBegin
    have alike := emptied (y := g.name) (.inr ref)
    rw [chosen.root] at alike
    have now : (d.store.emptied ((RowEvent.accesses (owedConsumes d.st.reach G rel)).map (·.place))).root?
        (.binding d.f.act g.name) = some w.held := by
      rcases alike with same | ⟨⟨v, eq⟩, _⟩
      · exact same.symm
      · have places := chosen.places
        rw [Option.some.inj eq] at places
        cases places
    refine .inr ⟨ref, w.held, w.targets, now, chosen.places, ?_⟩
    obtain ⟨i, _, last, _⟩ := recordedAfter d.reached d.running ran (.binding d.f.act g.name) w.held w.targets
      chosen.root chosen.places
    have joined : ∀ (T : Array Event) (A : List Event) (e : Event), (T ++ A.toArray).push e = T ++ (A ++ [e]).toArray := by
      intro T A e
      apply Array.ext'
      simp
    rw [afterRow_more (recording d.reached), joined]
    refine (valid_quiet _ _ last fun e he => ?_).mpr ⟨chosen.valid, fun e he => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
        obtain ⟨p, z, rfl, _⟩ := owed y hy
        intro _ _ _ kind
        cases kind
      · rw [List.mem_singleton.mp he]
        intro _ _ _ kind
        cases kind
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
        obtain ⟨p, z, rfl, root, dead, _⟩ := owed y hy
        refine ⟨spares_consume (p := p) rfl ?_, Creation.completes_none fun _ kind => by cases kind⟩
        rw [root]
        exact tracks.away mem valid (fun l hl eq => dead (inv.targets g mem valid l hl z eq))
          (fun k hk eq => dead (keys g mem valid k hk z eq)) chosen.root chosen.places
      · rw [List.mem_singleton.mp he]
        refine ⟨spares_ends rfl (fun hit => (apart g.name hit).1 rfl) ⟨fun q hq hit => ?_, fun q hq hit => ?_⟩,
          Creation.completes_none fun _ kind => by cases kind⟩
        · obtain ⟨y, eq⟩ := own _ hit
          have misses := apart y (by rw [← eq]; exact hit)
          exact (tracks.away mem valid misses.2.1 misses.2.2 chosen.root chosen.places).1 q hq eq
        · obtain ⟨y, eq⟩ := own _ hit
          have misses := apart y (by rw [← eq]; exact hit)
          exact (tracks.away mem valid misses.2.1 misses.2.2 chosen.root chosen.places).2 q hq eq

end Left

end DescribeProof.RootsLive
end Kernel
