import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.HostCalls
import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.StackWrites
import Whitefoot.OwnProofs.StepSharesReturns

/-!
# Several values written into the frames of one stack (#1876)

The host gives a call the values it writes through the call's arguments and an
outcome. Each is a lifecycle write, in the call's own step, in the host's
production or in the step that resumes the strand. This file writes them one
after the other into a stack of frames.

`Frames` is the stack: its top frame with the body and the state it is judged
at, which is the state its row leaves where the call does not wait, and the
frames that wait below it. `Lands` says of a place what a write there needs,
and `Level` says of a machine what every frame agrees with, shares and rests on.
One write keeps `Level` and `Lands` of each place it lies beside
(`write_one`, `lands_after`), so the writes of a call do (`write_pairs`).

Every host event is inert, and the mark on the host's own events changes no
kind, so neither changes what a frame agrees with (`Level.still`).
-/

namespace Kernel
namespace HostWrites

open RowControl StoreEdits RowKept WaitingWrites WaitingKept UpdateReturn SharesKept
open Realized (OpenIn StackStatesFit)

/-! ## The trace -/

theorem read_at {α : Type} {f : Event → α} {t t' : History} (h : t'.toList.map f = t.toList.map f) :
    t'.size = t.size ∧ ∀ i : Nat, (t'[i]?).map f = (t[i]?).map f := by
  refine ⟨?_, fun i => ?_⟩
  · have := congrArg List.length h
    rwa [List.length_map, List.length_map, Array.length_toList, Array.length_toList] at this
  · have := congrArg (fun l : List α => l[i]?) h
    simpa only [List.getElem?_map, Array.getElem?_toList] using this

/-- What a reference's validity reads of the trace is the kinds of its events
and, for the completion of an atomic statement, their strands [REF-2]. -/
theorem refValid_kinds {t t' : History} (h : t'.toList.map Event.kind = t.toList.map Event.kind)
    (own : t'.toList.map Event.strand = t.toList.map Event.strand) (r : Root) : refValid t' r = refValid t r := by
  obtain ⟨size, kinds⟩ := read_at h
  have strands := (read_at own).2
  unfold refValid refValidWith
  rw [HostCalls.lastBind_kinds h r, size]
  cases lastBind t r with
  | none => rfl
  | some x =>
    obtain ⟨i, ts, base⟩ := x
    dsimp only
    congr 1
    funext k
    have k' := kinds k
    have s' := strands k
    cases h1 : t'[k]? with
    | none =>
      cases h2 : t[k]? with
      | none => rfl
      | some b =>
        rw [h1, h2] at k'
        cases k'
    | some a =>
      cases h2 : t[k]? with
      | none =>
        rw [h1, h2] at k'
        cases k'
      | some b =>
        rw [h1, h2] at k' s'
        have k' : a.kind = b.kind := Option.some.inj k'
        have s' : a.strand = b.strand := Option.some.inj s'
        have calm : completesState r ts base a = completesState r ts base b := by
          unfold completesState
          rw [k', s']
        have same : invEvOf (fun _ => none) a = invEvOf (fun _ => none) b := by
          unfold invEvOf
          rw [k']
        dsimp only
        rw [calm, same]

theorem lastBind_inert (r : Root) : ∀ (evs : List Event) (t : History), (∀ e ∈ evs, ConsumeKeeps.InertKind e.kind) →
    lastBind (t ++ evs.toArray) r = lastBind t r
  | [], t, _ => by simp
  | e :: evs, t, inert => by
    have cons : t ++ (e :: evs).toArray = t.push e ++ evs.toArray := by simp
    rw [cons, lastBind_inert r evs _ fun x hx => inert x (List.mem_cons_of_mem _ hx)]
    exact (ConsumeKeeps.inert_step (inert e List.mem_cons_self)).1

/-! ## The frames -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A stack whose top frame `f` stands at the state `a` of its body `b`, over
the frames `callers`, each read with its valuation, the objects its strand
holds, with their types, and whether the strand is the entry's, whose frames
reach the storage of the entry's caller. -/
structure Frames (P Ty : Type) where
  f : Frame P
  callers : List (Frame P)
  b : Body Ty
  a : AState Ty
  v : Frame P → Valuation
  objects : List ObjId
  types : ObjId → Ty → Prop
  top : Prop

abbrev Frames.all (T : Frames P Ty) : List (Frame P) := T.f :: T.callers

/-- Frame `g` of the stack stands at the state `a` of body `b`. -/
def Frames.At (T : Frames P Ty) (R : Realized C P Ty) (g : Frame P) (b : Body Ty) (a : AState Ty) : Prop :=
  (g = T.f ∧ b = T.b ∧ a = T.a) ∨ (g ∈ T.callers ∧ ∃ fn r, R.nodeOf g.point = some (fn, r) ∧
    R.prog[fn]? = some b ∧ R.stateAt fn r = some a)

/-- What no write changes of the stack. -/
structure Frames.Static (T : Frames P Ty) (R : Realized C P Ty) : Prop where
  order : T.all.Pairwise fun f g => g.act.2 < f.act.2
  body : ∃ fn r, R.nodeOf T.f.point = some (fn, r) ∧ R.prog[fn]? = some T.b
  paths : ∀ z ∈ T.a.holders, ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved

/-- The code read with the valuations of the stack. -/
abbrev Frames.held (T : Frames P Ty) (R : Realized C P Ty) : Realized C P Ty :=
  { R with val := fun _ g => T.v g }

variable {R : Realized C P Ty} {T : Frames P Ty} {N N' m₀ : Machine P} {s : StrandId} {h : List ObjId}
  {q q' : Place} {ty ty' : Ty} {v : Owned} {L L₀ : List Place}

omit [Code C P] in
theorem Frames.At.body {g : Frame P} {b : Body Ty} {a : AState Ty} (here : T.At R g b a) (S : T.Static R) :
    g ∈ T.all ∧ ∃ fn r, R.nodeOf g.point = some (fn, r) ∧ R.prog[fn]? = some b := by
  rcases here with ⟨rfl, rfl, _⟩ | ⟨mem, fn, r, point, body, _⟩
  · exact ⟨List.mem_cons_self, S.body⟩
  · exact ⟨List.mem_cons_of_mem _ mem, fn, r, point, body⟩

/-- What the agreement and the shares of every frame rest on in store `u`. -/
structure Rests (R : Realized C P Ty) (T : Frames P Ty) (u : Store) : Prop where
  ranges : rangesWellFormed u = true
  nd : (u.roots.map (·.1)).Nodup
  facts : ∀ g b a, T.At R g b a → Facts R.tc (T.v g) u (R.rootTy T.all u) b g.act a
  names : ∀ g b a, T.At R g b a → ReferenceNames.Names u g.act b
  shares : ∃ G, frameShared R.tc (T.v T.f) u (R.rootTy T.all u) T.b T.f.act G T.a
  keeps : ∀ g ∈ T.callers, Keeps R (T.v g) u T.all g
  roots : ∀ above g rest, (above :: g :: rest) <:+ T.all → ∀ p ∈ above.dests,
    R.rootTy T.all u p.root = R.rootTy (g :: rest) u p.root
  opened : ∀ g ∈ T.all, (∃ b x, OpenIn R g b x) → ∀ o ∈ T.objects, ∀ t, T.types o t →
    R.rootTy T.all u (.state o) = some t
  lent : ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t → R.rootTy T.all u (callerRoot x) = some t
  bottom : ∀ k, T.all.getLast? = some k → k.dests = []

/-- What a write of a value of type `ty` at `q` needs in store `u`: the place
has the type and is there, every frame bears the write, and each place a frame
saves for its return lies apart from it. -/
structure Lands (R : Realized C P Ty) (T : Frames P Ty) (u : Store) (q : Place) (ty : Ty) : Prop where
  fixed : ∀ c, q.root ≠ .constant c
  position : pendingPosition R.tc u (R.rootTy T.all u) ty q = true
  site : ∀ g b a, T.At R g b a → Site u b g.act a q
  aside : ∀ above g rest, (above :: g :: rest) <:+ T.all → ∀ p ∈ above.dests, Aside R.tc ty q p

/-- Every frame of the stack agrees with machine `N` but at the places `L`. -/
structure Level (R : Realized C P Ty) (T : Frames P Ty) (N : Machine P) (L : List Place) : Prop where
  record : N.record = true
  recorded : ∀ r w ts, N.store.root? r = some w → w.targets = some ts →
    ∃ i, lastBind N.trace r = some (i, ts, w.support)
  rests : Rests R T N.store
  top : frameAgrees R.tc (T.v T.f) N.store N.trace (R.rootTy T.all N.store) T.b T.f.act L [] T.a = true
  low : (T.held R).SuspendedAgree N T.all L T.f T.callers
  fits : StackStatesFit R T.types N.store T.all T.objects L
  lent : T.top → ∀ x t, R.nodeOf.callerTy (callerRoot x) = some t →
    holdsFitExcept R.tc N.store t ⟨callerRoot x, []⟩ (L ++ T.all.flatMap (·.dests)) = true

omit [Code C P] in
/-- A step that keeps the store and what each reference's validity reads keeps
every frame's agreement. -/
theorem Level.still (old : Level R T N L) (store : N'.store = N.store) (record : N'.record = true)
    (last : ∀ r, lastBind N'.trace r = lastBind N.trace r)
    (valid : ∀ r, refValid N.trace r = true → refValid N'.trace r = true) : Level R T N' L where
  record := record
  recorded r w ts root targets := by
    rw [store] at root
    rw [last]
    exact old.recorded r w ts root targets
  rests := by
    rw [store]
    exact old.rests
  top := by
    rw [store]
    exact ConsumeKeeps.frameAgrees_valid (fun _ hq => hq) valid old.top
  low := ConsumeKeeps.suspendedAgree_valid (R := T.held R) (m := N) store valid T.callers L T.f old.low
  fits := by
    rw [store]
    exact old.fits
  lent := by
    rw [store]
    exact old.lent

omit [Code C P] in
theorem Level.inert (old : Level R T N L) (store : N'.store = N.store) (record : N'.record = true)
    (events : ∃ evs : List Event, N'.trace = N.trace ++ evs.toArray ∧ ∀ e ∈ evs, ConsumeKeeps.InertKind e.kind) :
    Level R T N' L := by
  refine old.still store record (fun r => ?_) (ConsumeKeeps.valid_inert events)
  obtain ⟨evs, trace, inert⟩ := events
  rw [trace]
  exact lastBind_inert r evs _ inert

omit [Code C P] in
theorem Level.emit (old : Level R T N L) (s : StrandId) {k : EvKind} (inert : ConsumeKeeps.InertKind k) :
    Level R T (N.emit s [k]) L := by
  obtain ⟨evs, trace, kinds⟩ := OtherSteps.emit_appends N s [k]
  refine old.inert (Machine.emit_store _ _ _) ((Machine.emit_record _ _ _).trans old.record)
    ⟨evs, trace, fun x hx => ?_⟩
  rw [List.mem_singleton.mp (kinds x hx)]
  exact inert

omit [Code C P] in
theorem Level.mark (old : Level R T N L) (n : Nat) : Level R T (N.markHost n) L :=
  old.still rfl old.record (HostCalls.lastBind_kinds (HostCalls.mark_kinds N n)) fun r ref => by
    rw [refValid_kinds (HostCalls.mark_kinds N n) (HostCalls.mark_strand N n) r]
    exact ref

omit [Code C P] in
/-- The frames keep the storage of the entry's caller but at the places left
open. -/
theorem Level.lends (level : Level R T N L) {u : Store} (store : u = N.store) {root : Prop} (top : root → T.top) :
    Realized.CallerKept R u root T.all L := by
  subst store
  exact ⟨level.rests.bottom, fun _ here => level.lent (top here)⟩

/-! ## One write -/

section One
variable (reach : R.Reached m₀) (S : T.Static R)

include reach in
theorem law_of : LawfulCells R.tc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := reach.1
  exact law

omit [Code C P] in
/-- The value is written as the result of a call is. -/
theorem written (law : LawfulCells R.tc) (at' : Level R T N L) (place : Lands R T N.store q ty)
    (fit : fitsTy R.tc ty v = true) (ok : lifecycleWrite N s h q (.owned v) = .ok N') :
    Write R.tc (R.rootTy T.all N.store) N.store N'.store N.trace N'.trace q ty v := by
  obtain ⟨put, trace⟩ := owned_write at'.record ok
  refine { law, put, fixed := place.fixed, position := place.position, fit, ranges := at'.rests.ranges, nd := ?_
           recorded := at'.recorded, trace := ⟨_, _, trace⟩ }
  obtain ⟨z, eq⟩ := resultRoot put
  rw [eq]
  exact HandleCount.unique_set at'.rests.nd _ _

variable (w : Write R.tc (R.rootTy T.all N.store) N.store N'.store N.trace N'.trace q ty v)
include reach S w

/-- No write of an owned value changes a type a frame of the stack declares. -/
theorem wrote_types {gs : List (Frame P)} (sub : ∀ x ∈ gs, x ∈ T.all) :
    R.rootTy gs N'.store = R.rootTy gs N.store := by
  refine RowShares.stackRootTy_put w.put ?_
  intro _ g hg c hc n hn same
  obtain ⟨D, declared, _⟩ := typed_walk w.typed w.fixed
  rw [same] at declared
  obtain ⟨⟨i, j⟩, point, body⟩ := Option.bind_eq_some_iff.mp hc
  have body : R.prog[i]? = some c := body
  have own := StackOrder.own_declared S.order (sub g hg) declared point body
  obtain ⟨t, ref⟩ := Guards.binder_ref reach.1.2.2.2.1 body hn
  rw [own] at ref
  cases ref

/-- The place written is in no binding of a frame that holds a reference. -/
theorem free_of {g : Frame P} {b : Body Ty} {a : AState Ty} (here : T.At R g b a)
    (names : ReferenceNames.Names N.store g.act b) :
    ∀ n held ts, N.store.root? (.binding g.act n) = some held → held.targets = some ts → q.root ≠ .binding g.act n := by
  intro n held ts root targets eq
  obtain ⟨mem, fn, r, point, body⟩ := here.body S
  obtain ⟨D, declared, _⟩ := typed_walk w.typed w.fixed
  rw [eq] at declared
  have own := StackOrder.own_declared S.order mem declared point body
  exact own_free reach body own names n held ts root targets rfl

omit reach S [Code C P] in
theorem names_after {act : ActId} {b : Body Ty} (old : ReferenceNames.Names N.store act b) :
    ReferenceNames.Names N'.store act b := by
  rintro x r ⟨held, ts, root, targets, sel⟩
  by_cases same : q.root = .binding act x
  · obtain ⟨z, eq⟩ := resultRoot w.put
    rw [eq, same, Store.root?_setRoot_self] at root
    obtain rfl := Option.some.inj root
    cases targets
  · exact old x r ⟨held, ts, (w.root_kept same).symm.trans root, targets, sel⟩

/-- What the frames rest on, they rest on after a write each of them bears. -/
theorem rests_after (old : Rests R T N.store) (place : Lands R T N.store q ty) : Rests R T N'.store := by
  have types := wrote_types reach S w fun _ hx => hx
  have low : ∀ {above g rest}, (above :: g :: rest) <:+ T.all →
      R.rootTy (g :: rest) N'.store = R.rootTy (g :: rest) N.store := fun suf =>
    wrote_types reach S w fun x hx => suf.subset (List.mem_cons_of_mem _ hx)
  have plain : ∀ y, some (Held.owned v) = some y → y.targets = none := fun y eq => by
    cases eq
    rfl
  refine { ranges := w.ranges_kept, nd := w.nd, facts := fun g b a here => ?_, names := fun g b a here => ?_
           shares := ?_, keeps := fun g hg => ?_, roots := fun above g rest suf p hp => ?_
           opened := fun g hg opened o ho t named => ?_, lent := fun x t typed => ?_
           bottom := old.bottom }
  · rw [types]
    exact w.facts (old.facts g b a here) (place.site g b a here)
  · exact names_after w (old.names g b a here)
  · obtain ⟨G, held⟩ := old.shares
    refine ⟨G, ?_⟩
    rw [types]
    have here : T.At R T.f T.b T.a := .inl ⟨rfl, rfl, rfl⟩
    have free := free_of reach S w here (old.names _ _ _ here)
    have site := place.site _ _ _ here
    have refs : RefsKept N.store N'.store T.f.act := .of_put w.put plain free
    exact frame_of_holders (fun z mem valid => (holder_of_frame held mem valid).put (law_of reach) (S.paths z mem)
      old.ranges w.put plain w.fixed w.typed (fun x root => site.clear z mem valid x root)
      (fun x root k hk _ => site.keys z mem valid x root k hk) free) (apart_kept refs held.2.2)
  · obtain ⟨⟨fn, r, b, a, G, point, body, state, _⟩, _⟩ := old.keeps g hg
    have here : T.At R g b a := .inr ⟨hg, fn, r, point, body, state⟩
    have site := place.site g b a here
    have idle := Idle.of_empty (old.facts g b a here).unprepared
    have node : ∀ {fn' r' : Nat} {b' : Body Ty} {a' : AState Ty}, R.nodeOf g.point = some (fn', r') →
        R.prog[fn']? = some b' → R.stateAt fn' r' = some a' → b' = b ∧ a' = a := by
      intro fn' r' b' a' point' body' state'
      rw [point] at point'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
      rw [body] at body'
      rw [state] at state'
      exact ⟨(Option.some.inj body').symm, (Option.some.inj state').symm⟩
    refine (old.keeps g hg).put reach (law_of reach) old.ranges w.put plain w.fixed w.typed types
      (free_of reach S w here (old.names _ _ _ here)) ?_ ?_ idle
    · rintro y held ⟨fn', r', b', a', point', body', state', reads⟩ root
      obtain ⟨rfl, rfl⟩ := node point' body' state'
      rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
      · exact site.clear z hz valid held root
      · have none_ := idle n held root
        cases held with
        | owned _ => rfl
        | ref _ => cases none_
        | range _ _ => cases none_
    · rintro y held ⟨fn', r', b', a', point', body', state', reads⟩ root k hk _
      obtain ⟨rfl, rfl⟩ := node point' body' state'
      rcases reads with ⟨z, hz, valid, rfl⟩ | ⟨n, _, _, _, rfl⟩
      · exact site.keys z hz valid held root k hk
      · obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hk
        rw [idle n held root] at targets
        cases targets
  · rw [types, low suf]
    exact old.roots above g rest suf p hp
  · rw [types]
    exact old.opened g hg opened o ho t named
  · rw [types]
    exact old.lent x t typed

/-- A place that a write lies beside takes its value after it. -/
theorem lands_after (old : Rests R T N.store) (place : Lands R T N.store q ty) (other : Lands R T N.store q' ty')
    (apart : Aside R.tc ty q q') : Lands R T N'.store q' ty' := by
  have types := wrote_types reach S w fun _ hx => hx
  refine ⟨other.fixed, ?_, fun g b a here => ?_, other.aside⟩
  · rw [types]
    obtain ⟨typed, both⟩ := Bool.and_eq_true_iff.mp other.position
    obtain ⟨filled, last⟩ := Bool.and_eq_true_iff.mp both
    have safe : Protected q q' := (w.settled apart).1
    exact Bool.and_eq_true_iff.mpr ⟨w.chain.typed safe typed, Bool.and_eq_true_iff.mpr
      ⟨(w.chain.filled safe).trans filled, (w.chain.last safe).trans last⟩⟩
  · exact w.site (old.facts g b a here) (place.site g b a here) (other.site g b a here)

omit reach S [Code C P] in
/-- The states of the objects the strand holds keep the shape of their
statements' types, and a write at a hole closes it. -/
theorem fits_after (old : Rests R T N.store) (sub : ∀ p ∈ L₀, p ∈ q :: L)
    (fits : StackStatesFit R T.types N.store T.all T.objects L₀) :
    StackStatesFit R T.types N'.store T.all T.objects L := by
  intro younger g older eq opened o ho
  obtain ⟨t, named, fit⟩ := fits younger g older eq opened o ho
  have typed := old.opened g (by rw [eq]; simp) opened o ho t named
  refine ⟨t, named, w.fits (protect fun _ => Nat.zero_le _) ?_ (holdsFit_mono (fun p hp => ?_) fit)⟩
  · simp [typedAt, typed, typeUnder, Place.covers]
  · rcases List.mem_append.mp hp with hole | dest
    · rcases List.mem_cons.mp (sub p hole) with rfl | hole
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hole)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ dest)

omit reach S [Code C P] in
/-- The storage of the entry's caller keeps the types it was lent at. -/
theorem lent_after (old : Rests R T N.store) (sub : ∀ p ∈ L₀, p ∈ q :: L) {x : String} {t : Ty}
    (given : R.nodeOf.callerTy (callerRoot x) = some t)
    (fits : holdsFitExcept R.tc N.store t ⟨callerRoot x, []⟩ (L₀ ++ T.all.flatMap (·.dests)) = true) :
    holdsFitExcept R.tc N'.store t ⟨callerRoot x, []⟩ (L ++ T.all.flatMap (·.dests)) = true := by
  have typed := old.lent x t given
  refine w.fits (protect fun _ => Nat.zero_le _) ?_ (holdsFit_mono (fun p hp => ?_) fits)
  · simp [typedAt, typed, typeUnder, Place.covers]
  · rcases List.mem_append.mp hp with hole | dest
    · rcases List.mem_cons.mp (sub p hole) with rfl | hole
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hole)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ dest)

end One

/-- A value written where every frame of the stack bears it leaves each frame
in agreement, and closes the hole the place was. -/
theorem write_one (reach : R.Reached m₀) (S : T.Static R) (at' : Level R T N L₀) (place : Lands R T N.store q ty)
    (fit : fitsTy R.tc ty v = true) (ok : lifecycleWrite N s h q (.owned v) = .ok N')
    (sub : ∀ p ∈ L₀, p ∈ q :: L) (sup : ∀ p ∈ L, p ∈ L₀) (aside : ∀ p ∈ L, Aside R.tc ty q p) :
    Level R T N' L ∧ ∀ q' ty', Lands R T N.store q' ty' → Aside R.tc ty q q' → Lands R T N'.store q' ty' := by
  have w := written (law_of reach) at' place fit ok
  have types := wrote_types reach S w fun _ hx => hx
  have rests := at'.rests
  have here : T.At R T.f T.b T.a := .inl ⟨rfl, rfl, rfl⟩
  have site := place.site _ _ _ here
  have facts := rests.facts _ _ _ here
  refine ⟨{ record := ?_, recorded := fun r x ts root targets => ?_, rests := rests_after reach S w rests place
            top := ?_, low := ?_, fits := fits_after w rests sub at'.fits
            lent := fun top x t given => lent_after w rests sub given (at'.lent top x t given) },
    fun q' ty' other apart => lands_after reach S w rests place other apart⟩
  · simp only [lifecycleWrite] at ok
    split at ok
    · cases ok
      exact (Machine.emit_record _ _ _).trans at'.record
    · cases ok
  · obtain ⟨i, o, eq⟩ := w.trace
    by_cases same : q.root = r
    · obtain ⟨z, set⟩ := resultRoot w.put
      rw [set, same, Store.root?_setRoot_self] at root
      obtain rfl := Option.some.inj root
      cases targets
    · rw [w.root_kept same] at root
      rw [eq]
      simpa only [Creation.last_push, Creation.written] using at'.recorded r x ts root targets
  · rw [types]
    exact w.frame facts site sub sup (fun p hp => w.settled (aside p hp)) at'.top
  · refine below_write (R := T.held R) (full := T.all) w rfl types
      (fun above g rest suf => wrote_types reach S w fun x hx => suf.subset (List.mem_cons_of_mem _ hx))
      (fun above g rest suf => ?_) T.callers L₀ L T.f (List.suffix_refl _) sub sup
      (fun x special => w.root_kept (site.dead x (facts.machine x special))) (fun p hp => w.settled (aside p hp)) at'.low
    have mem := mem_below suf
    obtain ⟨⟨fn, r, b, a, _, point, body, state, _⟩, _⟩ := rests.keeps g mem
    have here : T.At R g b a := .inr ⟨mem, fn, r, point, body, state⟩
    exact ⟨fn, r, b, a, point, body, state, rests.facts g b a here, place.site g b a here, fun p hp _ _ =>
      ⟨w.settled (place.aside above g rest suf p hp), rests.roots above g rest suf p hp⟩⟩

/-! ## The writes of a call -/

/-- The values `xs` are the ones the host gives for the places `ps`, each of
its place's type. The host may give fewer. -/
def Gives (tc : TypeCells Ty) : List (Place × Ty) → List (Place × Held) → Prop
  | _, [] => True
  | [], _ :: _ => False
  | (q, t) :: ps, (q', x) :: xs => q' = q ∧ (∃ v, x = .owned v ∧ fitsTy tc t v = true) ∧ Gives tc ps xs

/-- The values a call has the host write, written one after the other, leave
every frame in agreement but at the place the outcome goes to, which still
takes it. -/
theorem write_pairs (reach : R.Reached m₀) (S : T.Static R) {dest : Place} {td : Ty} :
    ∀ (ps : List (Place × Ty)) (xs : List (Place × Held)) {N : Machine P}, Gives R.tc ps xs →
      Level R T N [dest] → (∀ p ∈ ps, Lands R T N.store p.1 p.2) →
      ps.Pairwise (fun p p' => Aside R.tc p.2 p.1 p'.1) → (∀ p ∈ ps, Aside R.tc p.2 p.1 dest) →
      Lands R T N.store dest td → writePairs N s h xs = .ok N' → Level R T N' [dest] ∧ Lands R T N'.store dest td
  | _, [], N, _, at', _, _, _, place, ok => by
    simp only [writePairs, Except.ok.injEq] at ok
    rw [← ok]
    exact ⟨at', place⟩
  | [], _ :: _, _, given, _, _, _, _, _, _ => given.elim
  | (q, t) :: ps, (q', x) :: xs, N, given, at', lands, apart, aside, place, ok => by
    obtain ⟨rfl, ⟨v, rfl, fit⟩, given⟩ := given
    simp only [writePairs] at ok
    split at ok
    · rename_i N₁ one
      obtain ⟨first, apart⟩ := List.pairwise_cons.mp apart
      have away := aside _ List.mem_cons_self
      obtain ⟨at₁, next⟩ := write_one (L := [dest]) reach S at' (lands _ List.mem_cons_self) fit one
        (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
        (fun p hp => by rw [List.mem_singleton.mp hp]; exact away)
      exact write_pairs reach S ps xs given at₁
        (fun p hp => next p.1 p.2 (lands p (List.mem_cons_of_mem _ hp)) (first p hp)) apart
        (fun p hp => aside p (List.mem_cons_of_mem _ hp)) (next dest td place away) ok
    · cases ok

/-- The outcome closes the last hole. -/
theorem write_outcome (reach : R.Reached m₀) (S : T.Static R) (at' : Level R T N [q]) (place : Lands R T N.store q ty)
    (fit : fitsTy R.tc ty v = true) (ok : lifecycleWrite N s h q (.owned v) = .ok N') : Level R T N' [] :=
  (write_one reach S at' place fit ok (fun _ hp => hp) (fun _ hp => by cases hp) (fun _ hp => by cases hp)).1

end HostWrites
end Kernel
