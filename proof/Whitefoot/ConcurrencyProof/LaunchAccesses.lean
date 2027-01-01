module

public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinChildWalk
public import Whitefoot.ConcurrencyProof.MemberBirths
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.ReplayPlaces
public import Whitefoot.ConcurrencyProof.StepEvents
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-! # Where the accesses below a launched member lie (#830)

A member of a taken launch, and every strand below it, reaches each cell the
launch accumulates through a copy, so while no step names a copy, an access
made below the member is at a root the member owns or under none of the cells
(`accessFar`). The one access that may be under a cell is the machine's
release of an object after its end of life, which `Machine.objectReleaseAt`
marks. The walk goes over the actual execution with every interleaving
(`Kept.step`): a strand below the member steps by `JoinWrites.stepMoves` or
takes a step it owes, and any other strand adds nothing below the member.

Two members of one site, by their keys' origin and site number, belong to
one launch (`sharedLaunch`), since a taken launch counts its site.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's `PermissionSeparates`.
-/

@[expose] public section


namespace Kernel
namespace LaunchAccesses

open ReplaySides

variable {C P Q : Type} {b : MemberSite P} {z : StrandId} {k : MemberKey}

/-- A root the member owns, or a place under none of the launch's cells. -/
def Far (b : MemberSite P) (z : StrandId) (p : Place) : Prop :=
  OwnRoot z p.root ∨ ∀ cl ∈ b.cells, cl.places.covers p ≠ true

/-- No place is admitted for being an object's root: the walk keeps the
release after an end of life apart. -/
abbrev Never : Place → Prop := fun _ => False

/-- Program releases retain the admission checked on leaving the scope.
An object's own release can instead be recognized by the preceding event. -/
def Allowed (t : Strand P) : Pending → Prop
  | .release p _ => ({ kind := .consume, place := p } : Access).admitted t.writes = true
  | _ => True

/-- The record of a strand below member `z` at `u`: what `JoinWrites.Good`
says, but for a release of an object's root at the head of what it owes right
after the object's end of life, and redirects for every cell of the launch. -/
structure Record (b : MemberSite P) (z : StrandId) (u : Machine P) (t : Strand P) : Prop where
  good : JoinWrites.Good Never z { t with pending := t.pending.tail }
  tail : ∀ q ∈ t.pending.tail, Allowed t q
  head : ∀ q ∈ t.pending.head?, (JoinWrites.Due Never z t.reach q ∧ Allowed t q) ∨
    ∃ p walk o, q = .release p walk ∧ u.cleanupObject? p = some o ∧
      ChildEvents.lastOf u t.id =
        some { strand := t.id, kind := .endOfLife o false, origin := t.origin }
  maps : ∀ cl ∈ b.cells, ∃ copy, (cl.places, copy) ∈ t.redirect

theorem Record.ofGood {u : Machine P} {t : Strand P} (good : JoinWrites.Good Never z t)
    (maps : ∀ cl ∈ b.cells, ∃ copy, (cl.places, copy) ∈ t.redirect)
    (allowed : ∀ q ∈ t.pending, Allowed t q) : Record b z u t :=
  ⟨⟨good.dests, good.mode, fun q hq => good.queue q (List.mem_of_mem_tail hq), good.result,
    good.member, good.holding⟩, fun q hq => allowed q (List.mem_of_mem_tail hq),
    fun q hq => .inl ⟨good.queue q (List.mem_of_mem_head? hq), allowed q (List.mem_of_mem_head? hq)⟩, maps⟩

theorem Record.idle {u : Machine P} {t : Strand P} (h : Record b z u t) (empty : t.pending = []) :
    JoinWrites.Good Never z t :=
  ⟨h.good.dests, h.good.mode, fun q hq => (by rw [empty] at hq; cases hq), h.good.result,
    h.good.member, h.good.holding⟩

theorem lastOf_keep {u v : Machine P} {es : List Event} {y : StrandId}
    (tr : v.trace.toList = u.trace.toList ++ es) (others : ∀ e ∈ es, e.strand ≠ y) :
    ChildEvents.lastOf v y = ChildEvents.lastOf u y := by
  have quiet : es.reverse.find? (fun e => e.strand == y) = none :=
    List.find?_eq_none.mpr (by
      intro e he
      simpa using others e (List.mem_reverse.mp he))
  unfold ChildEvents.lastOf
  rw [tr, List.reverse_append, List.find?_append, quiet]
  rfl

/-- A record stays one while its strand makes no event. -/
theorem Record.keep {u v : Machine P} {t : Strand P} {es : List Event} (h : Record b z u t)
    (life : OtherStep.Life u v) (tr : v.trace.toList = u.trace.toList ++ es)
    (others : ∀ e ∈ es, e.strand ≠ t.id) : Record b z v t :=
  ⟨h.good, h.tail, fun q hq => (h.head q hq).imp id fun ⟨p, walk, o, eq, hc, last⟩ =>
    ⟨p, walk, o, eq, ChildEvents.cleanup_life life hc, (lastOf_keep tr others).trans last⟩, h.maps⟩

/-- A place the strand reaches through its redirects is under no cell, since
the redirects map every cell to a copy. -/
theorem far {t : Strand P} {p : Place} (plain : ∀ cl ∈ b.cells, cl.cell.outsideCopies = true)
    (maps : ∀ cl ∈ b.cells, ∃ copy, (cl.places, copy) ∈ t.redirect)
    (copies : Ordinary.CopyNames t.reach) (h : JoinWrites.StepFits Never z t p) : Far b z p := by
  rcases h with ⟨q, _, rfl⟩ | own | no
  · refine .inr fun cl hc => ?_
    obtain ⟨copy, mem⟩ := maps cl hc
    exact Ordinary.redirectedAway (by rw [ReplayPlaces.redirectOf]; exact mem) (plain cl hc) copies
  · exact .inl own.1
  · exact no.elim

theorem eventsOf {u v : Machine P} {es : List Event} (tr : v.trace.toList = u.trace.toList ++ es) :
    stepEvents u v = es := by
  unfold stepEvents
  rw [tr, show u.trace.size = u.trace.toList.length by simp, List.drop_left]

variable [Code C P] {c : C} {env : Env}

/-- Every redirect of a reached strand leads to a copy. -/
theorem copied {u : Machine P} (reach : Reaches c env (Machine.start c) u) :
    ∀ t ∈ u.strands, ∀ e ∈ t.redirect, e.2.outsideCopies = false := by
  refine reaches_invariant
    (fun u : Machine P => ∀ t ∈ u.strands, ∀ e ∈ t.redirect, e.2.outsideCopies = false) ?_ ?_ reach
  · intro t ht e he
    cases List.mem_singleton.mp ht
    exact absurd (show e ∈ ([] : List (CellPlaces × Place)) from he) List.not_mem_nil
  · intro a n src _ ih step t ht e he
    rcases HeldLive.stepRecords step with ⟨x, X, look, _, _, fol, all⟩ | same
    · have old : ∀ e ∈ X.redirect, e.2.outsideCopies = false := by
        rw [fol.same.redirect]
        exact ih x (List.mem_of_find?_eq_some look)
      rcases all t ht with was | rfl | born
      · exact ih t was e he
      · exact old e he
      · rcases born.copies e he with inner | ⟨i, eq⟩
        · rw [ReplayPlaces.redirectOf] at inner
          exact old e inner
        · rw [eq]
          exact ReplayPlaces.copyOutside _ _
    · rw [same] at ht
      exact ih t ht e he

/-- The origin of each access was reserved: every number on it had been
given to a started strand or a member in order. -/
theorem reservedEvents {u : Machine P} (reach : Reaches c env (Machine.start c) u) :
    ∀ (i : Nat) (e : Event) (a : Access), u.trace[i]? = some e → e.kind = .access a →
      Lineage.Reserved u e.origin := by
  refine reaches_invariant (fun u : Machine P => ∀ (i : Nat) (e : Event) (a : Access),
    u.trace[i]? = some e → e.kind = .access a → Lineage.Reserved u e.origin) ?_ ?_ reach
  · intro i e a found _
    rw [(Machine.start_event (List.mem_of_getElem? ((Array.getElem?_toList).trans found))).2.1]
    exact FrameStep.reservedNil _
  · intro m n src before ih step i e a found kind
    have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
    have rel := FrameStep.stepAt_rel inv step
    obtain ⟨es, tr⟩ := rel.trace
    have wider : ∀ o, Lineage.Reserved m o → Lineage.Reserved n o := fun o used y j pre =>
      Nat.lt_of_lt_of_le (used y j pre) (rel.grow y).2
    rcases traceAt tr.symm found with ⟨_, old⟩ | ⟨_, mem⟩
    · exact wider _ (ih i e a old kind)
    · rcases StepEvents.source step (by rw [eventsOf tr.symm]; exact mem) with
        ⟨_, org, x, here⟩ | ⟨_, _, term⟩
      · rw [org]
        exact wider _ (inv.origin here)
      · rw [term] at kind
        cases kind

/-- What the execution keeps below member `z` from its launch on: the member
stays listed, each strand below it has a `Record`, and each access made below
it is `Far` from the launch's cells or an object's release. -/
structure Kept (b : MemberSite P) (z : StrandId) (k : MemberKey) (u : Machine P) : Prop where
  member : (z, k) ∈ u.members
  records : ∀ y t, u.strand? y = some t → z <+: y → Record b z u t
  events : ∀ (i : Nat) (e : Event) (a : Access), u.trace[i]? = some e → e.kind = .access a →
    z <+: e.origin → Far b z a.place ∨ u.objectReleaseAt i = true

/-- What one step adds below the member. -/
structure StepNews (b : MemberSite P) (z : StrandId) (s : StrandId) (u v : Machine P)
    (ok : Access → Prop) : Prop where
  records : ∀ y t, v.strand? y = some t → z <+: y →
    (u.strand? y = some t ∧ y ≠ s) ∨ Record b z v t
  events : ∀ (i : Nat) (e : Event) (a : Access), u.trace.size ≤ i → v.trace[i]? = some e →
    e.kind = .access a → z <+: e.origin → ok a ∨ v.objectReleaseAt i = true

abbrev News (b : MemberSite P) (z s : StrandId) (u v : Machine P) :=
  StepNews b z s u v (fun a => Far b z a.place)

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {m : Machine P}

/-- A step of a strand below the member that takes a step the strand owes. -/
theorem owedNews {u v : Machine P} {s : StrandId} {t : Strand P} {q : Pending} {rest : List Pending}
    (plain : ∀ cl ∈ b.cells, cl.cell.outsideCopies = true)
    (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u s = some v)
    (get : u.strand? s = some t) (owed : t.pending = q :: rest) (record : Record b z u t) :
    StepNews b z s u v (fun a => Far b z a.place ∧ JoinWrites.StepFits Never z t a.place ∧ a.admitted t.writes = true) := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have other := OtherStep.Inv.path reach (OtherStep.Inv.start c)
  have life := (OtherStep.Inv.step (src := .strand s) other step).life
  have mem : t ∈ u.strands := List.mem_of_find?_eq_some get
  have tid := Lineage.foundId get
  have org : u.originOf t.id = t.origin := by
    rw [tid]
    simp [Machine.originOf, get]
  have copies : Ordinary.CopyNames t.reach := by
    intro e he
    rw [ReplayPlaces.redirectOf] at he
    exact copied reach t mem e he
  obtain ⟨w, ef, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨t', get', active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (get.symm.trans get')
  have made := ReplaySteps.commitOf step raw
  subst made
  rw [stepStrand_pending live get active room owed] at raw
  have dues : ∀ q' ∈ rest, JoinWrites.Due Never z t.reach q' := by
    intro q' hq
    refine record.good.queue q' ?_
    show q' ∈ t.pending.tail
    rw [owed]
    exact hq
  have tail : ∀ q' ∈ rest, Allowed t q' := by
    rw [← show t.pending.tail = rest by rw [owed]; rfl]
    exact record.tail
  have head := record.head q (by simp [owed])
  have own : ∀ X : Strand P, X.id = s → w.strands = Strands.setL u.strands X →
      Record b z (commit w ef) X → ∀ y t', (commit w ef).strand? y = some t' → z <+: y →
        (u.strand? y = some t' ∧ y ≠ s) ∨ Record b z (commit w ef) t' := by
    intro X id strands now y t' found _
    have found' : (u.setStrand X).strand? y = some t' :=
      (ChildWrites.strand?_of (m := commit w ef) (n := u.setStrand X) strands y).symm.trans found
    by_cases eq : y = s
    · refine .inr ?_
      rw [ChildEvents.strand?_setStrand (id.trans eq.symm) found']
      exact now
    · rw [FrameStep.strand?_setStrand_other u (by rw [id]; exact eq)] at found'
      exact .inl ⟨found', eq⟩
  cases q with
  | release p walk =>
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i w' pend run
    injection raw with hw _
    subst hw
    obtain ⟨_, same, ends⟩ := JoinWrites.releaseLog (W := fun _ => True) run trivial
    obtain ⟨es, tr, each⟩ := ChildEvents.release_shape inv.record run
    refine ⟨own { t with steps := t.steps + 1, pending := pend ++ rest } tid ?_ ?_, ?_⟩
    · rw [Strands.setStrand_strands, same]
    · refine Record.ofGood ⟨record.good.dests, record.good.mode, ?_, record.good.result,
        record.good.member, record.good.holding⟩ record.maps ?_
      · intro q' hq
        rcases List.mem_append.mp hq with new | old
        · obtain ⟨o, rfl⟩ := ends q' new
          exact rfl
        · exact dues q' old
      intro q' hq
      rcases List.mem_append.mp hq with new | old
      · obtain ⟨o, rfl⟩ := ends q' new
        trivial
      · cases q' <;> exact tail _ old
    · intro i e a ge found kind _
      have tr' : (commit (w'.setStrand { t with steps := t.steps + 1, pending := pend ++ rest })
          ef).trace.toList = u.trace.toList ++
            ({ strand := t.id, kind := .access { kind := .consume, place := p },
               origin := u.originOf t.id } : Event) :: es := tr
      rcases ChildWrites.traceAt₁ tr' found with ⟨lt, _⟩ | ⟨rfl, rfl⟩ | inside
      · omega
      · have same' : a = { kind := .consume, place := p } := (EvKind.access.inj kind).symm
        subst same'
        rcases head with ⟨due, adm⟩ | ⟨p', walk', o, eq, hc, last⟩
        · exact .inl ⟨far plain record.maps copies (JoinWrites.Fits.step due), JoinWrites.Fits.step due, adm⟩
        · injection eq with ep _
          subst ep
          refine .inr (ChildEvents.objectReleaseAt_of found (ChildEvents.cleanup_life life hc) ?_)
          rw [tr', ← Array.length_toList, List.take_left, org]
          exact last
      · exact absurd kind (each e inside a)
  | endOfLife o to =>
    have none' : to = none := by
      rcases head with ⟨h, _⟩ | ⟨_, _, _, eq, _⟩
      · exact h
      · cases eq
    subst none'
    simp only [pendingStep] at raw
    split at raw <;> try contradiction
    rename_i w' pend run
    injection raw with hw _
    subst hw
    obtain ⟨ob, walk, rfl, tr, same, hob, after⟩ := ChildEvents.endOfLife_shape inv.record run
    have zero : ob.handles = 0 := by
      obtain ⟨ob', hob', zero⟩ := other.owes t mem (.endOfLife o none) (by
        rw [owed]
        exact List.mem_cons_self)
      rw [hob] at hob'
      cases hob'
      exact zero
    let X : Strand P := { t with
      steps := t.steps + 1
      pending := Pending.release ⟨ob.kind.root o, []⟩ walk :: rest }
    have tr' : (commit (w'.setStrand X) ef).trace.toList = u.trace.toList ++
        [(⟨t.id, .endOfLife o false, u.originOf t.id, false⟩ : Event)] := tr
    refine ⟨own X tid ?_
      ⟨⟨record.good.dests, record.good.mode, fun q' hq => dues q' hq, record.good.result,
        record.good.member, record.good.holding⟩, fun q hq => by cases q <;> exact tail _ hq, ?_, record.maps⟩, ?_⟩
    · exact congrArg (fun L => Strands.setL L X) same
    · intro q' hq
      have eq : q' = .release ⟨ob.kind.root o, []⟩ walk := (Option.some.inj hq).symm
      refine .inr ⟨_, walk, o, eq,
        ChildWalk.cleanupAt ⟨o, { ob with live := false }, after, rfl, zero, rfl⟩, ?_⟩
      have last := ChildEvents.lastOf_endOfLife tr'
      rw [org] at last
      exact last
    · intro i e a ge found kind _
      rcases traceAt tr' found with ⟨lt, _⟩ | ⟨_, inside⟩
      · omega
      · rw [List.mem_singleton.mp inside] at kind
        cases kind
  | drop act =>
    rcases ReplaySteps.pending_strands raw with ⟨_, _, no, _⟩ | ⟨_, _, strands⟩
    · exact absurd rfl (no act)
    let X : Strand P := { t with
      steps := t.steps + 1
      pending := rest
      completed := t.completed || (t.frames.isEmpty && rest.isEmpty) }
    refine ⟨own X tid strands ?_, ?_⟩
    · exact Record.ofGood ⟨record.good.dests, record.good.mode, dues, record.good.result,
        record.good.member, record.good.holding⟩ record.maps (fun q hq => by cases q <;> exact tail _ hq)
    simp only [pendingStep] at raw
    split at raw
    · contradiction
    injection raw with hw _
    have adds : Adds ChildEvents.NonAcc u w := by
      rw [← hw]
      exact (((Adds.refl u).emit (ChildEvents.activationEnd_nonAcc _ _)).dropOne _).set _
    obtain ⟨es, tr, each⟩ := adds
    have tr' : (commit w ef).trace.toList = u.trace.toList ++ es := tr
    intro i e a ge found kind _
    rcases traceAt tr' found with ⟨lt, _⟩ | ⟨_, inside⟩
    · omega
    · exact absurd kind (each e inside a)

/-- A step of a strand below the member that owes nothing. Each access it makes
is far: none is the release of an object. -/
theorem rowNewsOfRows {u v : Machine P} {s : StrandId} {t : Strand P}
    (sites : LaunchesFitIn c J V den env m ∧ WaitingRowsIn c V env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u s = some v)
    (rest : Reaches c env v m) (kept : Kept b z k u) (get : u.strand? s = some t)
    (below : z <+: s) (empty : t.pending = []) :
    News b z s u v ∧ ∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a →
      Far b z a.place ∧ JoinWrites.StepFits Never z t a.place := by
  have plain := Ordinary.originalCell names launch
  have mem : t ∈ u.strands := List.mem_of_find?_eq_some get
  have record := kept.records s t get below
  have good := record.idle empty
  have copies : Ordinary.CopyNames t.reach := by
    intro e he
    rw [ReplayPlaces.redirectOf] at he
    exact copied reach t mem e he
  obtain ⟨w, ef, raw⟩ := stepBy_next step
  obtain ⟨live, ⟨t', get', active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (get.symm.trans get')
  have facts : JoinWrites.Stepping c Never z u t := by
    refine ⟨good, ?_, ?_, ?_, ?_⟩
    · intro f hf
      exact ⟨Lineage.chain below (StrandOrigins.frameOwner reach get hf).under,
        StrandOrigins.homes reach s t get f hf⟩
    · intro f fs store evs ctl mode pending frames row
      refine ⟨names u s ⟨reach, v, step, rest⟩ _ _ _ _ _ _ get mode pending frames row, ?_⟩
      cases wait : ctl.waits with
      | false => rfl
      | true =>
        have inside : z <+: f.origin := Lineage.chain below
          (StrandOrigins.frameOwner reach get (by rw [frames]; exact List.mem_cons_self)).under
        have may := sites.2 u t f fs store evs ctl z k ⟨reach, .step _ _ _ (.strand s) step rest⟩
          mem mode pending frames row wait kept.member inside
        have unbarred := MemberSite.unbarredOfFit launch sites.1 permitted starts.2.2.2.1
        rw [← starts.1, ← starts.2.1] at unbarred
        simp [Member.barred, may] at unbarred
    · intro o to ps ob pend
      rw [empty] at pend
      cases pend
    · intro js cells next mode i hi x found
      rcases good.mode with run | ⟨js', cells', next', mode', inside, _⟩
      · rw [mode] at run
        cases run
      · rw [mode] at mode'
        cases mode'
        exact (kept.records i x found (inside i hi)).good.result
  obtain ⟨log, strands⟩ := JoinWrites.stepMoves get live active room facts step
  have each : ∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a →
      Far b z a.place ∧ JoinWrites.StepFits Never z t a.place := by
    intro e he a kind
    have fits := log.events he
    rw [kind] at fits
    exact ⟨far plain record.maps copies fits, fits⟩
  refine ⟨⟨?_, ?_⟩, each⟩
  · intro y t' found _
    have mem' : t' ∈ v.strands := List.mem_of_find?_eq_some found
    by_cases old : t' ∈ u.strands
    · have look := strand?_of_nodup (strandIds_nodup reach) old
      rw [Lineage.foundId found] at look
      by_cases eq : y = s
      · subst eq
        cases Option.some.inj (get.symm.trans look)
        exact .inr (Record.ofGood good record.maps (by simp [empty]))
      · exact .inl ⟨look, eq⟩
    · have now := (strands t' mem').resolve_left old
      have noOld : ∀ a ∈ u.strands, a.id = t'.id → a.pending = [] := by
        intro a memA same
        have look := strand?_of_nodup (strandIds_nodup reach) memA
        rw [same, Lineage.foundId found] at look
        by_cases eq : y = s
        · subst y
          cases Option.some.inj (look.symm.trans get)
          exact empty
        have changed : v.strand? y ≠ u.strand? y := by
          rw [found, look]
          exact fun h => old ((Option.some.inj h).symm ▸ memA)
        have gone := ((frameRecords _ _ c env u v (.strand s) reach step).1 y eq changed).1
        rw [look] at gone
        cases gone
      have allowed : ∀ q ∈ t'.pending, Allowed t' q := by
        intro q hq
        rcases OtherStep.newEntries (src := .strand s) reach step t' mem' q hq with ⟨a, ha, id, was⟩ | new
        · rw [noOld a ha id] at was
          cases was
        cases q with
        | release p walk =>
          rcases new with ⟨_, adm⟩ | ⟨a, ha, id, _, _, was, _⟩
          · exact adm
          · rw [noOld a ha id] at was
            cases was
        | _ => trivial
      refine .inr (Record.ofGood now ?_ allowed)
      rcases HeldLive.stepRecords (src := .strand s) step with ⟨x, X, here, _, _, fol, all⟩ | same
      · cases Option.some.inj (get.symm.trans here)
        rcases all t' mem' with was | rfl | born
        · exact absurd was old
        · rw [fol.same.redirect]
          exact record.maps
        · intro cl hc
          obtain ⟨copy, mapped⟩ := record.maps cl hc
          obtain ⟨_, _, _, _, _, _, inner⟩ := born.starter now.member
          refine ⟨copy, inner.subset ?_⟩
          rw [ReplayPlaces.redirectOf, fol.same.redirect]
          exact mapped
      · rw [same] at mem'
        exact absurd mem' old
  · intro i e a ge found kind _
    have rel := FrameStep.stepAt_rel (src := .strand s)
      (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step
    obtain ⟨es, tr⟩ := rel.trace
    rcases traceAt tr.symm found with ⟨lt, _⟩ | ⟨_, inside⟩
    · omega
    · exact .inl (each e (by rw [eventsOf tr.symm]; exact inside) a kind).1

theorem rowNews {u v : Machine P} {s : StrandId} {t : Strand P}
    (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u s = some v)
    (rest : Reaches c env v m) (kept : Kept b z k u) (get : u.strand? s = some t)
    (below : z <+: s) (empty : t.pending = []) :
    News b z s u v ∧ ∀ e ∈ stepEvents u v, ∀ a, e.kind = .access a →
      Far b z a.place ∧ JoinWrites.StepFits Never z t a.place :=
  rowNewsOfRows ⟨sites.1, sites.2.1⟩ permitted names launch starts reach step rest kept get below empty

/-- A step of a strand not below the member adds nothing below it: a strand
it starts below the member would be the member itself or run in an origin of
a strand below it. -/
theorem outsideNews {u v : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (present : ∃ x, u.strand? z = some x) (outside : ¬ z <+: src.concerns) :
    News b z src.concerns u v := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel inv step
  have away : ∀ x, u.strand? src.concerns = some x → ¬ z <+: u.originOf src.concerns :=
    fun x get pre => outside
      (((StrandOrigins.everyone reach _ x get).origin inv get).longest z present pre)
  refine ⟨?_, ?_⟩
  · intro y t found below
    have ne : y ≠ src.concerns := fun eq => outside (eq ▸ below)
    by_cases same : v.strand? y = u.strand? y
    · exact .inl ⟨same.symm.trans found, ne⟩
    exfalso
    have absent := (rel.strands y ne same).1
    rcases HeldLive.stepRecords step with ⟨x, _, get, _⟩ | eq
    · have going : src ≠ .terminate := by
        rintro rfl
        exact same (ChildWrites.strand?_of (HeldLive.terminateStrands step) y)
      obtain ⟨j, child⟩ := StrandOrigins.started reach step going ne absent found
      rw [child] at below
      rcases Lineage.lastChild below with sub | self
      · exact away x get sub
      · obtain ⟨x', here⟩ := present
        rw [child, ← self, here] at absent
        cases absent
    · exact same (ChildWrites.strand?_of eq y)
  · intro i e a ge found kind below
    exfalso
    obtain ⟨es, tr⟩ := rel.trace
    rcases traceAt tr.symm found with ⟨lt, _⟩ | ⟨_, inside⟩
    · omega
    rcases StepEvents.source step (by rw [eventsOf tr.symm]; exact inside) with
      ⟨_, org, x, get⟩ | ⟨_, _, term⟩
    · rw [org] at below
      exact away x get below
    · rw [term] at kind
      cases kind

theorem Kept.stepOfRows {u v : Machine P} {src : StepSource}
    (sites : LaunchesFitIn c J V den env m ∧ WaitingRowsIn c V env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (kept : Kept b z k u) : Kept b z k v := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have other := OtherStep.Inv.path reach (OtherStep.Inv.start c)
  have rel := FrameStep.stepAt_rel inv step
  have life := (OtherStep.Inv.step other step).life
  obtain ⟨es, tr⟩ := rel.trace
  have root : z ≠ [] := by
    rw [starts.2.2.2.2.1]
    simp
  have news : News b z src.concerns u v := by
    by_cases below : z <+: src.concerns
    · cases src with
      | terminate => exact absurd (List.prefix_nil.mp below) root
      | host s =>
        exfalso
        simp only [stepAt] at step
        split at step <;> try contradiction
        cases get : u.strand? s with
        | none => simp [produceStep, get] at step
        | some t =>
          unfold produceStep at step
          rw [get] at step
          rcases (kept.records s t get below).good.mode with run | ⟨_, _, _, join, _⟩
          · have run' : t.mode = .run := run
            simp [run'] at step
          · have join' : t.mode = .joining _ _ _ := join
            simp [join'] at step
      | strand s =>
        have step' : stepBy c env u s = some v := step
        obtain ⟨_, _, raw⟩ := stepBy_next step'
        obtain ⟨_, ⟨t, get, _⟩, _⟩ := stepStrand_next_shape raw
        cases owed : t.pending with
        | cons q ps =>
          have added := owedNews (Ordinary.originalCell names launch) reach step' get owed
            (kept.records s t get below)
          exact ⟨added.records, fun i e a ge seen kind under =>
            (added.events i e a ge seen kind under).imp_left And.left⟩
        | nil =>
          exact (rowNewsOfRows sites permitted names launch starts reach step' rest kept get below owed).1
    · exact outsideNews reach step (Birth.listed reach z k kept.member starts.2.2.1) below
  refine ⟨rel.members _ kept.member, ?_, ?_⟩
  · intro y t found below
    rcases news.records y t found below with ⟨old, ne⟩ | now
    · refine (kept.records y t old below).keep life tr.symm fun e he same => ?_
      rw [Lineage.foundId old] at same
      rcases StepEvents.source step (by rw [eventsOf tr.symm]; exact he) with
        ⟨mine, _⟩ | ⟨host, _⟩
      · exact ne (same.symm.trans mine)
      · rw [← same, host] at below
        exact root (List.prefix_nil.mp below)
    · exact now
  · intro i e a found kind below
    rcases traceAt tr.symm found with ⟨_, old⟩ | ⟨ge, _⟩
    · exact (kept.events i e a old kind below).imp id (ChildEvents.flag_step other inv step)
    · exact news.events i e a ge found kind below

theorem Kept.step {u v : Machine P} {src : StepSource}
    (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (kept : Kept b z k u) : Kept b z k v :=
  Kept.stepOfRows ⟨sites.1, sites.2.1⟩ permitted names launch starts reach step rest kept

private theorem freshAtLaunch (starts : b.Starts z k) :
    ∀ w, Lineage.Reserved b.before w → ¬ z <+: w := by
  have eq : z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + k.index] := by
    have h := starts.2.2.2.2.1
    rwa [starts.1] at h
  intro w used pre
  rw [eq] at pre
  have := used _ _ pre
  omega

/-- Accesses before the launch and in the launch step itself have origins
already reserved before the children were allocated. -/
theorem noAccessAtLaunch (launch : b.Occurs c env m) (starts : b.Starts z k)
    {i : Nat} {e : Event} {a : Access} (found : b.start.trace[i]? = some e) (kind : e.kind = .access a)
    (below : z <+: e.origin) : False := by
  have fresh := freshAtLaunch starts
  have inv := FrameStep.inv_reaches launch.1 (FrameStep.inv_start c)
  have step : stepAt c env b.before (.strand b.starter.id) = some b.start :=
    launch.2.2.2.2.2.2.2.1
  obtain ⟨es, tr⟩ := (FrameStep.stepAt_rel inv step).trace
  rcases traceAt tr.symm found with ⟨_, old⟩ | ⟨_, inside⟩
  · exact fresh _ (reservedEvents launch.1 i e a old kind) below
  · rcases StepEvents.source step (by rw [eventsOf tr.symm]; exact inside) with
      ⟨_, org, x, get⟩ | ⟨_, _, term⟩
    · rw [org] at below
      exact fresh _ (inv.origin get) below
    · rw [term] at kind
      cases kind

/-- At its launch a member is new, and so is every strand and every access
below it. -/
theorem Kept.start (launch : b.Occurs c env m) (starts : b.Starts z k) : Kept b z k b.start := by
  have fresh := freshAtLaunch starts
  have inv := FrameStep.inv_reaches launch.1 (FrameStep.inv_start c)
  refine ⟨starts.2.2.2.2.2.2, ?_, ?_⟩
  · intro y t found below
    have mem : t ∈ b.start.strands := List.mem_of_find?_eq_some found
    rw [← Lineage.foundId found] at below
    obtain ⟨base, _, _, _, old, _, data⟩ := JoinProtection.launchStep launch
    rw [data.2.2.1] at mem
    rcases JoinWrites.setMem mem with rfl | prior
    · exact absurd below (fresh b.starter.id
        (inv.ids b.starter (List.mem_of_find?_eq_some launch.2.1)))
    · obtain ⟨blank, _, maps⟩ := ((JoinWrites.startLog (W := fun _ => True) base b.starter.id
        b.frame.origin (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0
        b.entries).2 t prior).resolve_left (fun h => fresh _ (inv.ids t (old ▸ h)) below)
      exact Record.ofGood blank.good maps (by simp [blank.2.2.1])
  · intro i e a found kind below
    exact (noAccessAtLaunch launch starts found kind below).elim

/-- What a taken launch keeps of a member it started holds at the machine it is
on the path to. -/
theorem keptThroughRows (sites : LaunchesFitIn c J V den env m ∧ WaitingRowsIn c V env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k) :
    ∀ {n}, Reaches c env b.start n → Reaches c env n m → Kept b z k n := by
  intro n path rest
  suffices along : ∀ u v, Reaches c env u v → Reaches c env (Machine.start c) u →
      Reaches c env v m → Kept b z k u → Kept b z k v from
    along b.start n path
      (launch.1.tail (s := .strand b.starter.id) launch.2.2.2.2.2.2.2.1) rest
      (Kept.start launch starts)
  intro u v run
  induction run with
  | refl => exact fun _ _ kept => kept
  | step a d w src step later ih =>
    intro pre post kept
    exact ih (pre.tail step) post
      (kept.stepOfRows sites permitted names launch starts pre step (Lineage.append later post))

theorem keptThrough (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k) :
    ∀ {n}, Reaches c env b.start n → Reaches c env n m → Kept b z k n :=
  keptThroughRows ⟨sites.1, sites.2.1⟩ permitted names launch starts

theorem keptAt (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k) :
    Kept b z k m :=
  keptThrough sites permitted names launch starts launch.2.2.2.2.2.2.2.2 (.refl _)

/-- An access made below a member of a taken launch, not an object's release,
is at a root the member owns or under none of the launch's cells. -/
theorem accessFarOfRows (sites : LaunchesFitIn c J V den env m ∧ WaitingRowsIn c V env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    {i : Nat} {e : Event} {a : Access} (found : m.trace[i]? = some e) (kind : e.kind = .access a)
    (below : z <+: e.origin) (rel : m.objectReleaseAt i = false) : Far b z a.place := by
  rcases (keptThroughRows sites permitted names launch starts
      launch.2.2.2.2.2.2.2.2 (.refl _)).events i e a found kind below with far | flagged
  · exact far
  · rw [rel] at flagged
    cases flagged

theorem accessFar (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    {i : Nat} {e : Event} {a : Access} (found : m.trace[i]? = some e) (kind : e.kind = .access a)
    (below : z <+: e.origin) (rel : m.objectReleaseAt i = false) : Far b z a.place :=
  accessFarOfRows ⟨sites.1, sites.2.1⟩ permitted names launch starts found kind below rel

/-- What `sharedLaunch` carries: a taken site is one its origin has counted,
and two taken members of one site are of one launch. -/
def Shared (c : C) (env : Env) (u : Machine P) : Prop :=
  (∀ y k, (y, k) ∈ u.members → k.taken = true → k.site < (u.counts k.origin).sites) ∧
  ∀ y k y' k', (y, k) ∈ u.members → (y', k') ∈ u.members → k.taken = true → k'.taken = true →
    k.origin = k'.origin → k.site = k'.site →
    ∃ b : MemberSite P, b.Occurs c env u ∧ b.Starts y k ∧ b.Starts y' k'

/-- A taken launch counts its site. -/
private theorem siteCounted {n : Machine P} (launch : b.Occurs c env n) :
    (b.before.counts b.frame.origin).sites < (b.start.counts b.frame.origin).sites := by
  obtain ⟨base, _, _, _, strands, sites, data⟩ := JoinProtection.launchStep launch
  have here : base.strand? b.starter.id = some b.starter :=
    (ChildWrites.strand?_of strands b.starter.id).trans launch.2.1
  have more := (StepEvents.Before.launch b.frame.origin (b.before.counts b.frame.origin).sites
    b.cells b.starter.reach b.entries base 0 (StepEvents.Before.start here)).sites b.frame.origin
  have same : b.start.counts b.frame.origin = (startMembers base b.starter.id b.frame.origin
      (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries).1.counts
        b.frame.origin := by
    unfold Machine.counts
    rw [data.2.2.2]
    rfl
  rw [same]
  omega

/-- A taken key that a step adds is of a launch the step makes. -/
theorem bornAt {a n : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) a) (step : stepAt c env a src = some n) :
    ∀ y k, (y, k) ∈ n.members → (y, k) ∉ a.members → k.taken = true →
      ∃ b : MemberSite P, b.Occurs c env n ∧ b.before = a ∧ b.start = n ∧ b.Starts y k := by
  intro y k mem new taken
  cases src with
  | strand s =>
    obtain ⟨_, b, occurs, _, _, _, before, start⟩ :=
      (Launch.progress (Launch.reachedValid reach) step).birth y k mem new taken n reach (.refl _)
    exact ⟨b, occurs, before, start, JoinProtection.startsOf occurs (by rw [start]; exact mem)
      (by rw [before]; exact new)⟩
  | host s =>
    rw [Birth.host_members step] at mem
    exact absurd mem new
  | terminate =>
    rw [Birth.terminate_members step] at mem
    exact absurd mem new

/-- From an in-order prefix, any taken member at the next machine has
just been born. This includes the step that first takes permission. -/
theorem coveredAfterNone {u : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some m)
    (none : NoneTaken u) : CoveredIn V den m := by
  intro i e a y key found kind _ mem taken below
  have new : (y, key) ∉ u.members := by
    intro old
    have := (none.2 _ old).symm.trans taken
    cases this
  obtain ⟨b, launch, _, start, starts⟩ := bornAt reach step y key mem new taken
  exact (noAccessAtLaunch launch starts (i := i) (by rw [start]; exact found) kind below).elim

theorem Shared.step {a n : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) a) (h : Shared c env a)
    (step : stepAt c env a src = some n) : Shared c env n := by
  have newborn := bornAt reach step
  have number : ∀ y k, (y, k) ∈ n.members → (y, k) ∉ a.members → k.taken = true →
      k.site = (a.counts k.origin).sites ∧ k.site < (n.counts k.origin).sites := by
    intro y k mem new taken
    obtain ⟨b, occurs, before, start, starts⟩ := newborn y k mem new taken
    have more := siteCounted occurs
    have site := starts.2.1
    rw [← starts.1, start] at more
    rw [before] at more site
    exact ⟨site, by omega⟩
  refine ⟨?_, ?_⟩
  · intro y k mem taken
    by_cases old : (y, k) ∈ a.members
    · exact Nat.lt_of_lt_of_le (h.1 y k old taken) (StepEvents.sites step _)
    · exact (number y k mem old taken).2
  · intro y k y' k' mem mem' taken taken' origin site
    by_cases old : (y, k) ∈ a.members <;> by_cases old' : (y', k') ∈ a.members
    · obtain ⟨b, occurs, starts, starts'⟩ := h.2 y k y' k' old old' taken taken' origin site
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := occurs
      exact ⟨b, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.tail step⟩, starts, starts'⟩
    · have below := h.1 y k old taken
      have here := (number y' k' mem' old' taken').1
      rw [origin, site] at below
      omega
    · have below := h.1 y' k' old' taken'
      have here := (number y k mem old taken).1
      rw [← origin, ← site] at below
      omega
    · obtain ⟨b, occurs, before, start, starts⟩ := newborn y k mem old taken
      exact ⟨b, occurs, starts, JoinProtection.startsOf occurs (by rw [start]; exact mem')
        (by rw [before]; exact old')⟩

private theorem shared (reach : Reaches c env (Machine.start c) m) : Shared c env m := by
  refine reaches_invariant (Shared c env) ⟨?_, ?_⟩ (fun _ _ _ before h step => h.step before step)
    reach
  · intro y k mem
    simp [Machine.start, Machine.startAt] at mem
  · intro y k y' k' mem
    simp [Machine.start, Machine.startAt] at mem

/-- Two taken members whose keys name one origin and one site number are
direct children of one launch. -/
theorem sharedLaunch (reach : Reaches c env (Machine.start c) m) {y y' : StrandId}
    {k k' : MemberKey} (mem : (y, k) ∈ m.members) (mem' : (y', k') ∈ m.members)
    (taken : k.taken = true) (taken' : k'.taken = true) (origin : k.origin = k'.origin)
    (site : k.site = k'.site) :
    ∃ b : MemberSite P, b.Occurs c env m ∧ b.Starts y k ∧ b.Starts y' k' :=
  (shared reach).2 y k y' k' mem mem' taken taken' origin site

/-- A step adds no member to a taken site some of whose members are there. -/
theorem siblingListed {a n : Machine P} {src : StepSource}
    (reach : Reaches c env (Machine.start c) a) (step : stepAt c env a src = some n) {y y' : StrandId}
    {k k' : MemberKey} (mem : (y, k) ∈ a.members) (mem' : (y', k') ∈ n.members)
    (taken : k.taken = true) (taken' : k'.taken = true) (origin : k.origin = k'.origin)
    (site : k.site = k'.site) : (y', k') ∈ a.members := by
  by_cases old : (y', k') ∈ a.members
  · exact old
  · exfalso
    have below := (shared reach).1 y k mem taken
    obtain ⟨b, _, before, _, starts⟩ := bornAt reach step y' k' mem' old taken'
    have here := starts.2.1
    rw [before, ← origin, ← site] at here
    omega

end LaunchAccesses
end Kernel
