import Whitefoot.ConcurrencyProof.SerialMemberOwed
import Whitefoot.ConcurrencyProof.SerialLike
import Whitefoot.ConcurrencyProof.ReplayMatch

/-!
# What the running member's step leaves shared

`SerialMemberStep.row_lowers` compares the stores of the running member's row
and of its starter's below. This file adds what `LevelShared` names, as
`SerialLike.Like` with no root compared. A row changes no part of it but the
claims it counts, which are as many on both sides (`row_shared`).

The member's saved destinations name no copy, and its bottom frame has none, at
every machine of its run (`dests`): so the starter reaches the place the
member's stands for.
-/

namespace Kernel.SerialMemberShared

open SerialSites SerialMember SerialMemberStart SerialMemberTwin SerialMemberStep SerialMemberOwed
open SerialEffects (claims claimed)

/-! ## The claims of a row -/

section claims
variable {P : Type} {m n : Machine P}

/-- Counting accesses adds to each object's record its claims. -/
theorem noted (i : ObjId) : ∀ (xs : List Access) (m : Machine P),
    (m.noteClaims xs).obj? i = (m.obj? i).map fun ob => { ob with claims := ob.claims + claimed xs i }
  | [], m => by
    show m.obj? i = _
    cases m.obj? i <;> rfl
  | x :: xs, m => by
    rw [FrameStep.noteClaims_cons, noted i xs, ReplayKeep.claim_obj, Option.map_map]
    refine congrArg (fun g => Option.map g (m.obj? i)) (funext fun ob => ?_)
    dsimp only [Function.comp]
    by_cases h : x.claim = true ∧ x.place.root = .word i
    · have hit : claims i x = true := Bool.and_eq_true_iff.mpr ⟨h.1, decide_eq_true h.2⟩
      have count : claimed (x :: xs) i = claimed xs i + 1 := List.countP_cons_of_pos hit
      have sum : ob.claims + 1 + claimed xs i = ob.claims + claimed (x :: xs) i := by omega
      rw [ite_eq_left h, ← sum]
    · have miss : ¬ claims i x = true := fun hit =>
        h ⟨(Bool.and_eq_true_iff.mp hit).1, of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2⟩
      have count : claimed (x :: xs) i = claimed xs i := List.countP_cons_of_neg miss
      rw [ite_eq_right h, count]

theorem row_obj (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) (i : ObjId) :
    (ReplaySteps.rowMachine m s store evs).obj? i =
      (m.obj? i).map fun ob => { ob with claims := ob.claims + claimed (RowEvent.accesses evs) i } :=
  (noted i (RowEvent.accesses evs) _).trans
    (congrArg (Option.map _) (HeldLive.obj?_emit ({ m with store } : Machine P) s (evs.map RowEvent.toEvKind) i))

theorem quiet_row (evs : List RowEvent) : ∀ k ∈ evs.map RowEvent.toEvKind, SerialJoins.hostKind k = false := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> rfl

theorem stamped_obj (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent)
    (stamp : WindowStamp) (i : ObjId) :
    (m.afterStampedRow s store evs stamp).obj? i =
      (m.obj? i).map fun ob => { ob with claims := ob.claims + claimed (RowEvent.accesses evs) i } := by
  rw [Machine.afterStampedRow_eq]
  exact (noted i (RowEvent.accesses evs) _).trans
    (congrArg (Option.map _) (HeldLive.obj?_emit ({ m with store } : Machine P) s (stamp.kinds evs) i))

theorem quiet_stamped (stamp : WindowStamp) (evs : List RowEvent) :
    ∀ k ∈ stamp.kinds evs, SerialJoins.hostKind k = false := by
  intro k hk
  rcases List.mem_append.mp hk with row | boundary
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
    cases e <;> rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp boundary
    rfl

/-- The rows of two strands that claim each word as often leave alike what the
levels share, no root compared. -/
theorem row_like (left right : WindowStamp) {G : StrandId → Bool} {L : Nat} {S : StrandId}
    (h : SerialLike.Like (fun _ => False) (fun _ => False) G L S m n) (s t : StrandId) (below above : Store)
    {evs evs' : List RowEvent}
    (same : ∀ i, claimed (RowEvent.accesses evs') i = claimed (RowEvent.accesses evs) i) :
    SerialLike.Like (fun _ => False) (fun _ => False) G L S (m.afterStampedRow s below evs' left)
      (n.afterStampedRow t above evs right) := by
  have first := (h.store (s := below) (t := above) (fun _ no => no.elim) fun _ no => no.elim).quietBoth s t
    (quiet_stamped left evs') (quiet_stamped right evs)
  have objects : ∀ i, (m.afterStampedRow s below evs' left).obj? i =
      (n.afterStampedRow t above evs right).obj? i := by
    intro i
    rw [stamped_obj, stamped_obj, h.objects, same]
  simp only [Machine.afterStampedRow_eq] at objects ⊢
  obtain ⟨_, eq⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs')
    (({ m with store := below } : Machine P).emit s (left.kinds evs'))
  obtain ⟨_, eq'⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
    (({ n with store := above } : Machine P).emit t (right.kinds evs))
  rw [eq, eq'] at objects ⊢
  exact ⟨first.recordL, first.recordR, first.ended, first.taken, objects, first.walks, first.counts,
    first.history, first.roots, first.live, first.strands, first.gone, first.members, first.level, first.here⟩

end claims

/-! ## The destinations of a member's frames -/

section solo
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {m n start u : Machine P} {b : MemberSite P} {z : StrandId} {k : MemberKey}
  {t : Strand P}

/-- A member's record at its launch: one frame, that saves no destination. -/
theorem born_blank (occ : b.Occurs c env n) (starts : b.Starts z k) (look : b.start.strand? z = some t) :
    (∃ g, t.frames = [g]) ∧ JoinWrites.Blank t := by
  have step := occ.2.2.2.2.2.2.2.1
  have absent := Birth.bornAbsent (src := .strand b.starter.id) occ.1 step starts.2.2.2.2.2.2
    starts.2.2.2.2.2.1 starts.2.2.1
  obtain ⟨t', look', _, _, g, frames, _⟩ := Birth.bornFrame (src := .strand b.starter.id) occ.1 step
    starts.2.2.2.2.2.2 starts.2.2.2.2.2.1 starts.2.2.1
  obtain rfl : t = t' := Option.some.inj (look.symm.trans look')
  have id : t.id = z := ReplaySteps.foundId look
  obtain ⟨base, _, _, _, old, _, data⟩ := JoinProtection.launchStep occ
  have mem := List.mem_of_find?_eq_some look
  have fresh : t ∉ b.before.strands := fun h =>
    List.find?_eq_none.mp absent t h (by simp [id])
  refine ⟨⟨g, frames⟩, ?_⟩
  rw [data.2.2.1] at mem
  rcases JoinWrites.setMem mem with eq | prior
  · exfalso
    have own : z = b.starter.id := id.symm.trans ((congrArg Strand.id eq).trans rfl)
    rw [own, occ.2.1] at absent
    cases absent
  · exact ((JoinWrites.startLog (W := fun _ => True) base b.starter.id b.frame.origin
      (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries).2 t prior).elim
        (fun h => absurd (old ▸ h) fresh) fun h => h.1

theorem born_dests (occ : b.Occurs c env n) (starts : b.Starts z k) (look : b.start.strand? z = some t) :
    ReplayMatch.Dests t := by
  obtain ⟨⟨g, frames⟩, blank⟩ := born_blank occ starts look
  have none_ : g.dests = [] := blank.1 g (by rw [frames]; exact List.mem_singleton_self g)
  constructor
  · intro g' hg d hd
    rw [frames] at hg
    rw [List.mem_singleton.mp hg, none_] at hd
    cases hd
  · rw [frames]
    exact none_

theorem dests_along (mf : MemberFacts c env J V den T m) (live : m.ended = none)
    (birth : MemberStart c env m z k start)
    (mode : ∀ w, StepsAlone c env.solo z (fun _ => True) start w → ∀ t, w.strand? z = some t → t.mode = .run) :
    ∀ {w : Machine P}, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) start u → ∀ t, u.strand? z = some t → ReplayMatch.Dests t →
      ∃ t', w.strand? z = some t' ∧ ReplayMatch.Dests t' := by
  intro w path
  induction path with
  | refl => exact fun _ t look D => ⟨t, look, D⟩
  | step a b _ _ move _ ih =>
    intro before t look D
    have F := ReplaySides.soloFacts mf birth live before
    obtain ⟨t', look', D'⟩ := ReplayMatch.destsStep look (mode _ before t look)
      (PendingStep.soloRecord birth before look) D F.rows F.names move
    exact ih (ReplayControl.snoc before trivial move) t' look' D'

end solo

/-! ## The running member's -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st t : Strand P} {later : List (Strand P)}
  {k : MemberKey}

/-- The destinations saved in the running member's frames name no copy, and its
bottom frame has none. -/
theorem dests (h : Runner c env J T L n os o x st k) : ReplayMatch.Dests x := by
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  have live := h.stage.live
  obtain ⟨⟨t₀, look₀, _⟩, _⟩ := born h.site.launch h.starts
  obtain ⟨t', look', D⟩ := dests_along mf live h.position.birth
    (fun w path => PlaceSource.soloRunning h.site.launch h.starts
      (fun u path => (ReplaySides.soloFacts mf h.position.birth live path).rows) path)
    h.position.alone (.refl _) t₀ look₀ (born_dests h.site.launch h.starts look₀)
  obtain ⟨t, look, control, _⟩ := h.position.control
  obtain rfl : t = t' := Option.some.inj (look.symm.trans look')
  have same : x.frames = t.frames := control.1
  exact ⟨by rw [same]; exact D.plain, by rw [same]; exact D.bottom⟩

/-- The starter claims each word as often as the member's row does: neither a
copy nor a cell is a word. -/
theorem claimed_below (h : Runner c env J T L n os o x st k) (mem : o ∈ os) (i : ObjId) :
    ∀ evs : List RowEvent, (∀ a ∈ RowEvent.accesses evs, ReplayKeep.OnSite o.site (· ∈ o.parts) x.id a.place) →
      claimed (RowEvent.accesses (evs.map (RowEvent.onStack o.site x.id))) i = claimed (RowEvent.accesses evs) i
  | [], _ => rfl
  | .refBind _ _ _ :: evs, sites => claimed_below h mem i evs sites
  | .access a _ :: evs, sites => by
    have rest := claimed_below h mem i evs fun b hb => sites b (List.mem_cons_of_mem _ hb)
    have words : (o.site.onStack x.id a.place).root = .word i ↔ a.place.root = .word i := by
      rcases ReplayKeep.placeCases h.waiter.inside (sites a List.mem_cons_self) with ⟨X, _, hX, at', stack⟩ | ⟨_, stack⟩
      · constructor
        · intro root
          have root : (o.site.starter.reached X.cell).root = .word i := (congrArg Place.root stack).symm.trans root
          rcases cell_counted h mem hX with ⟨_, _, eq⟩ | ⟨_, _, eq, _⟩ <;>
            rw [eq] at root <;> cases root
        · intro root
          have root : (copyPlace (x.id, 0) X.index).root = .word i := (congrArg Place.root at').symm.trans root
          cases root
      · rw [stack]
    have one : claims i { a with place := o.site.onStack x.id a.place } = claims i a :=
      congrArg (a.claim && ·) (decide_eq_decide.mpr words)
    refine List.countP_cons.trans (Eq.trans ?_ List.countP_cons.symm)
    rw [one]
    exact congrArg (· + if claims i a = true then 1 else 0) rest

/-- The row of the running member's step and its starter's leave alike what the
levels share. Of the rows it takes what `SerialMemberStep.row_lowers` gives. -/
theorem stamped_shared (left right : WindowStamp) (h : Runner c env J T L n os o x st k) (mem : o ∈ os) {G : StrandId → Bool} {S : StrandId}
    (like : SerialLike.Like (fun _ => False) (fun _ => False) G L S m n) {evs evs' : List RowEvent}
    (sites : ∀ a ∈ RowEvent.accesses evs', ReplayKeep.OnSite o.site (· ∈ o.parts) x.id a.place)
    (same : ∀ i, claimed (RowEvent.accesses evs') i = claimed (RowEvent.accesses evs) i) (s t : StrandId)
    (below above : Store) :
    SerialLike.Like (fun _ => False) (fun _ => False) G L S
      (m.afterStampedRow s below (evs'.map (RowEvent.onStack o.site x.id)) left)
      (n.afterStampedRow t above evs right) :=
  row_like left right like s t below above fun i => (claimed_below h mem i evs' sites).trans (same i)

theorem row_shared (h : Runner c env J T L n os o x st k) (mem : o ∈ os) {G : StrandId → Bool} {S : StrandId}
    (like : SerialLike.Like (fun _ => False) (fun _ => False) G L S m n) {evs evs' : List RowEvent}
    (sites : ∀ a ∈ RowEvent.accesses evs', ReplayKeep.OnSite o.site (· ∈ o.parts) x.id a.place)
    (same : ∀ i, claimed (RowEvent.accesses evs') i = claimed (RowEvent.accesses evs) i) (s t : StrandId)
    (below above : Store) :
    SerialLike.Like (fun _ => False) (fun _ => False) G L S
      (ReplaySteps.rowMachine m s below (evs'.map (RowEvent.onStack o.site x.id)))
      (ReplaySteps.rowMachine n t above evs) :=
  stamped_shared ⟨none, []⟩ ⟨none, []⟩ h mem like sites same s t below above

end running

end Kernel.SerialMemberShared
