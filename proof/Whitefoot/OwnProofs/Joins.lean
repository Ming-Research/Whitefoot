import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Reach
import Whitefoot.OwnProofs.WordPlaces

/-!
# Part L4, block E (#926): joins and loop heads keep the frame invariant, and the start agrees

The forward pass reads only earlier outputs. Its final tables therefore give
the inputs used at every node. At a loop head the settled summary also
accounts for every backedge, including one back to node zero.
-/

namespace Kernel

namespace Joins

variable {Ty : Type} [DecidableEq Ty]

abbrev Summaries (Ty : Type) := List (Nat × List (Holder Ty))

variable {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool} {b : Body Ty}
  {extra : Summaries Ty} {po : PassOut Ty}

def incoming (b : Body Ty) (po : PassOut Ty) (j : Nat) :=
  (preds b j).filterMap fun i => (po.outs[i]?).bind id

def input (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passInput (ctxAt tc pr b j) (incoming b po j) (summaryAt extra j)

def output (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) :=
  passEvents (ctxAt tc pr b j) (input tc pr b extra po j).1 ((b.nodes[j]?).getD {}).evs

/-- The state a node's events leave, apart from their rejections, is each
event's step in turn from the state on entry. -/
theorem passEvents_fst (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) :
    (passEvents c a es).1 = es.foldl (fun s e => (evStep c s e).1) a := by
  unfold passEvents
  generalize ([] : List OwnRejection) = rs
  induction es generalizing a rs with
  | nil => rfl
  | cons e es ih => exact ih _ _

structure Recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (po : PassOut Ty) (j : Nat) : Prop where
  before : po.ins[j]? = some (some (input tc pr b extra po j).1)
  after : po.outs[j]? = some (some (output tc pr b extra po j).1)
  clean : po.rejections = [] → (input tc pr b extra po j).2 = []

omit [DecidableEq Ty] in
theorem earlier {i j : Nat} (hi : i ∈ preds b j) : i < j :=
  List.mem_range.mp (List.mem_filter.mp hi).1

theorem read_old {α : Type} (xs : List α) (x : α) {i j : Nat} (h : i < j) :
    (xs.set j x)[i]? = xs[i]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons a xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem read_new {α : Type} (xs : List α) (x : α) {j : Nat} (h : j < xs.length) :
    (xs.set j x)[j]? = some x := by
  induction xs generalizing j with
  | nil => simp at h
  | cons a xs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem filter_eq {α β : Type} {f g : α → Option β} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem input_step {j k : Nat} (h : j ≤ k) :
    input tc pr b extra (passStep tc pr b extra po k) j = input tc pr b extra po j := by
  unfold input incoming
  congr 1
  apply filter_eq
  intro i hi
  simp only [passStep, read_old _ _ (Nat.lt_of_lt_of_le (earlier hi) h)]

def firstNodes (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) : PassOut Ty :=
  (List.range n).foldl (passStep tc pr b extra)
    { ins := List.replicate b.nodes.length none, outs := List.replicate b.nodes.length none, rejections := [] }

theorem recorded_first (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) (n : Nat) (hn : n ≤ b.nodes.length) :
    let p := firstNodes tc pr b extra n
    p.ins.length = b.nodes.length ∧ p.outs.length = b.nodes.length ∧
      ∀ j < n, Recorded tc pr b extra p j := by
  induction n with
  | zero => simp [firstNodes]
  | succ k ih =>
    have heq : firstNodes tc pr b extra (k + 1) =
        passStep tc pr b extra (firstNodes tc pr b extra k) k := by
      simp [firstNodes, List.range_succ]
    rw [heq]
    obtain ⟨hi, ho, prev⟩ := ih (by omega)
    let p := firstNodes tc pr b extra k
    refine ⟨by simp only [passStep, List.length_set, hi], by simp only [passStep, List.length_set, ho], ?_⟩
    intro j hj
    have he := input_step (tc := tc) (pr := pr) (b := b) (extra := extra) (po := p) (Nat.le_of_lt_succ hj)
    have hout : output tc pr b extra (passStep tc pr b extra p k) j = output tc pr b extra p j := by
      unfold output
      rw [he]
    have clean : (passStep tc pr b extra p k).rejections = [] →
        p.rejections = [] ∧ (input tc pr b extra p k).2 = [] := by
      change p.rejections ++ (input tc pr b extra p k).2 ++ (output tc pr b extra p k).2 = [] → _
      simp only [List.append_eq_nil_iff]
      exact fun h => h.1
    by_cases hjk : j = k
    · subst j
      constructor
      · rw [he]
        exact read_new p.ins _ (by rw [show p.ins.length = _ from hi]; omega)
      · rw [hout]
        exact read_new p.outs _ (by rw [show p.outs.length = _ from ho]; omega)
      · rw [he]
        exact fun h => (clean h).2
    · have lt : j < k := by omega
      have recj := prev j lt
      constructor
      · rw [he]
        exact (read_old p.ins (some (input tc pr b extra p k).1) lt).trans recj.before
      · rw [hout]
        exact (read_old p.outs (some (output tc pr b extra p k).1) lt).trans recj.after
      · rw [he]
        exact fun h => recj.clean (clean h).1

theorem recorded (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (extra : Summaries Ty) {j : Nat} (hj : j < b.nodes.length) :
    Recorded tc pr b extra (runPass tc pr b extra) j :=
  (recorded_first tc pr b extra _ (Nat.le_refl _)).2.2 j hj

theorem settle_pass (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (n : Nat) (extra : Summaries Ty) :
    (settle tc pr b n extra).1 = runPass tc pr b (settle tc pr b n extra).2.1 := by
  obtain ⟨_, _, h⟩ := settle_eq_runPass tc pr b n extra
  rw [h]

theorem entry_empty (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (hp : b.params = []) (hn : 0 < b.nodes.length) :
    (analyzeBody tc pr b).pass.ins[0]? = some (some ({} : AState Ty)) := by
  change (settle tc pr b (summaryFuel b) []).1.ins[0]? = _
  rw [settle_pass, (recorded tc pr b _ hn).before]
  simp [input, passInput, entryState, hp, ctxAt, enterHolders]

/-- The entry's frame agrees with the empty state in a store whose roots are
all named constants' values, as the start's are (`Machine.start`): no root is
a binding of the entry's activation. -/
theorem empty_agrees (tc : TypeCells Ty) (val : Valuation) (rt : Root → Option Ty)
    (b : Body Ty) (hp : b.params = []) {s : Store}
    (hc : ∀ e ∈ s.roots, ∃ x v, e = ((Root.constant x : Root), (Held.owned v : Held))) :
    frameAgrees tc val s #[] rt b ([], 0) [] [] {} = true := by
  have hb : ∀ a x, s.root? (.binding a x) = none := by
    intro a x
    unfold Store.root?
    cases hf : s.roots.find? (·.1 == .binding a x) with
    | none => rfl
    | some e =>
      obtain ⟨y, v, rfl⟩ := hc e (List.mem_of_find?_eq_some hf)
      have := List.find?_some hf
      simp at this
  have hacts : ∀ act, s.activationRoots act = [] := by
    intro act
    unfold Store.activationRoots
    generalize s.roots = xs at hc ⊢
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      obtain ⟨y, v, rfl⟩ := hc e (by simp)
      simpa [List.filterMap_cons] using ih (fun e' he => hc e' (List.mem_cons_of_mem _ he))
  have hpo : passedRefsOutside s ([], 0) = true := by
    unfold passedRefsOutside
    rw [List.all_eq_true]
    intro e he
    obtain ⟨y, v, rfl⟩ := hc e he
    rfl
  have hrw : rangesWellFormed s = true := by
    unfold rangesWellFormed
    rw [List.all_eq_true]
    intro e he
    obtain ⟨y, v, rfl⟩ := hc e he
    rfl
  have hr : rowsApartHeld s b ([], 0) = true := by
    simp [rowsApartHeld, List.all_eq_true, hp, hb]
  simp [frameAgrees, hr, fitsIn, liveFit, entryTargetsFit, temporariesFit, ownersLive,
    refsTyped, entriesTyped, heldWellFormed, hpo, hrw, hacts, hp]

end Joins

theorem startAgrees : StartAgrees := by
  intro C P Ty code dec R hr
  have he : R.nodeOf (Code.entry R.code) = some (0, 0) := hr.2.2.2.2.2.2.2.2.2.1
  have hp : entryTakesNothing R.prog = true := hr.2.2.2.2.2.2.2.2.2.2.1
  let f : Frame P := { point := Code.entry R.code, act := ([], 0), origin := [] }
  let st : Strand P := { id := [], frames := [f] }
  have hrun : RunningFrame R.code R.env (Machine.start R.code) [] st f :=
    ⟨.refl _, rfl, rfl, rfl, rfl, [], rfl⟩
  obtain ⟨fn, j, hpoint, hs⟩ := realizes_at hr hrun
  change R.nodeOf (Code.entry R.code) = _ at hpoint
  rw [he] at hpoint
  cases hpoint
  unfold stepRealizes stepRealizesAt at hs
  cases ha : nodeAt? R.tc R.prog R.pr 0 0 with
  | none => rw [ha] at hs; contradiction
  | some triple =>
    unfold nodeAt? at ha
    cases hb : R.prog[0]? with
    | none => simp [hb] at ha
    | some b =>
      have hem : b.params = [] := by simpa [entryTakesNothing, hb] using hp
      have hn : 0 < b.nodes.length := by
        cases h : b.nodes with
        | nil => simp [hb, h] at ha
        | cons => simp
      have hin := Realized.stateAt_of (R := R) hb (Joins.entry_empty R.tc (R.pr 0) b hem hn)
      refine ⟨rfl, ?_⟩
      intro _ s strand hst
      have hx : strand ∈ [st] := List.mem_of_find?_eq_some (show [st].find? (·.id == s) = _ from hst)
      have heq := List.mem_singleton.mp hx
      subst strand
      have hc : ∀ e ∈ (Machine.start R.code : Machine P).store.roots,
          ∃ x v, e = ((Root.constant x : Root), (Held.owned v : Held)) := by
        intro ⟨r, h⟩ hm
        obtain ⟨x, v, _, rfl, rfl⟩ := Machine.start_root_mem hm
        exact ⟨x, v, rfl⟩
      exact ⟨⟨0, 0, b, {}, he, hb, hin, Joins.empty_agrees _ _ _ b hem hc⟩, trivial⟩

namespace Joins

variable {Ty : Type} [DecidableEq Ty]

/-! ## What a shorter anchor still selects -/

def Under (o : Option Sel) (q : Place) : Prop := ∃ p, ovCell o p ∧ p.covers q = true

def UnderBase (o : Option Sel) (q : RunBase) : Prop := Under o q ∨ ∃ es, o = some (.elems q es)

/-- What a reference's places and range base have to a selection it was formed
below, outside every frozen object's value: only such places are written, so
the comparison of a reference with a write asks no more. -/
def Encloses (o : Option Sel) (ts : List Place) (base : Option RunBase) : Prop :=
  (∀ q ∈ ts, q.root.isFrozen = false → Under o q) ∧ ∀ q, base = some q → q.root.isFrozen = false → UnderBase o q

/-- A place under a selection, or in a frozen value reached from there. -/
def Covered (st : Store) (o : Option Sel) (q : Place) : Prop := Under o q ∨ EnteredO st o q

/-- `Encloses` with the places in frozen values, each reached from what the
selection reaches [REF-1]. -/
def EnclosesIn (st : Store) (o : Option Sel) (ts : List Place) (base : Option RunBase) : Prop :=
  (∀ q ∈ ts, Covered st o q) ∧ ∀ q, base = some q → Covered st o q ∨ ∃ es, o = some (.elems q es)

theorem Covered.under {st : Store} {o : Option Sel} {q : Place} (h : Covered st o q) (nf : q.root.isFrozen = false) :
    Under o q :=
  h.resolve_right fun e => by rw [e.frozen] at nf; cases nf

theorem EnclosesIn.outside {st : Store} {o : Option Sel} {ts : List Place} {base : Option RunBase}
    (h : EnclosesIn st o ts base) : Encloses o ts base :=
  ⟨fun q hq nf => (h.1 q hq).under nf, fun q hq nf => (h.2 q hq).imp_left (·.under nf)⟩

/-- A place under a selection lies under one it reaches. -/
theorem Under.reach {o : Option Sel} {q : Place} (h : Under o q) :
    ∃ p ∈ ovReach o, p.covers q = true := by
  obtain ⟨a, ha, cov⟩ := h
  obtain ⟨p, hp, le⟩ := ov_cell_reach ha
  exact ⟨p, hp, ov_covers_trans le cov⟩

theorem Under.of_mem {o : Option Sel} {p q : Place} (h : p ∈ ovPlaces o)
    (cov : p.covers q = true) : Under o q := ⟨p, .inl h, cov⟩

def Resolved (l : Loc Ty) : Prop := ∀ s ∈ l.known.steps, s ≠ .deref

section
variable {tc : TypeCells Ty} {v : Valuation} {st : Store} {act : ActId}
  {a : RPlace Ty} {ts : List Place} {base : Option RunBase}

omit [DecidableEq Ty] in
theorem under_iff {t : Nat × String} {s : List (StepR Ty)} {crossed : Crossed} {q : Place} :
    concretizesB tc v st act (.cover a t s crossed) q = true ↔ Covered st (concretize tc v st act a) q := by
  show (concretize tc v st act a).any (fun x => x.holds q || x.reach.any (Place.enters st · q)) = true ↔
    Covered st (concretize tc v st act a) q
  cases concretize tc v st act a with
  | none =>
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact absurd h ov_cell_none
    · exact absurd h ov_reach_none
  | some x =>
    show (x.holds q || x.reach.any (Place.enters st · q)) = true ↔ _
    rw [Bool.or_eq_true, List.any_eq_true]
    exact or_congr ov_holds_iff ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, entered_iff.mp h⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, entered_iff.mpr h⟩⟩

omit [DecidableEq Ty] in
theorem cover_iff {t : Nat × String} {s : List (StepR Ty)} {crossed : Crossed} :
    locSelects tc v st act (.cover a t s crossed) ts base = true ↔
      EnclosesIn st (concretize tc v st act a) ts base := by
  simp only [locSelects, EnclosesIn, Bool.and_eq_true, List.all_eq_true, under_iff]
  cases base with
  | none => simp
  | some b =>
    simp only [Bool.or_eq_true, under_iff, Option.some.injEq, forall_eq']
    cases concretize tc v st act a with
    | none => simp
    | some sel => cases sel <;> simp

omit [DecidableEq Ty] in
theorem enclosed_of_selects {l : Loc Ty} (hs : locSelects tc v st act l ts base = true) :
    EnclosesIn st (concretize tc v st act l.known) ts base := by
  cases l with
  | cover => exact cover_iff.mp hs
  | path p =>
    simp only [Loc.known]
    cases h : concretize tc v st act p with
    | none => simp [locSelects, h] at hs
    | some sel =>
      cases sel with
      | one q =>
        simp [locSelects, h, Sel.matchesCapture] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨fun x hx => .inl (.of_mem hx (ov_covers_refl x)), fun _ e => by cases e⟩
      | elems b es =>
        simp [locSelects, h] at hs
        have hb : base = some b := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hs).2
        have hprefix := Sel.matchesCapture_prefix (x := .elems b ts) (walk := .elems b es)
          (steps := p.steps) (by simpa only [Sel.places, Sel.base?, ← hb] using hs)
        refine ⟨fun x hx => .inl (.of_mem (hprefix.places_subset hx) (ov_covers_refl x)), ?_⟩
        intro q hq
        rw [hb] at hq
        cases hq
        exact .inr ⟨_, rfl⟩

omit [DecidableEq Ty] in
theorem encloses_of_selects {l : Loc Ty} (hs : locSelects tc v st act l ts base = true) :
    Encloses (concretize tc v st act l.known) ts base := (enclosed_of_selects hs).outside

omit [DecidableEq Ty] in
/-- A location keeps selecting what it selected where its known path selects the
same, in another store or activation, and what it selected in a frozen value is
still reached from there. -/
theorem selects_moved {l : Loc Ty} {v' : Valuation} {u : Store} {act' : ActId}
    (same : concretize tc v' u act' l.known = concretize tc v st act l.known)
    (reached : ∀ q, q ∈ ts ∨ (∃ b, base = some b ∧ b.toPlace = q) → EnteredO st (concretize tc v st act l.known) q →
      EnteredO u (concretize tc v st act l.known) q)
    (hs : locSelects tc v st act l ts base = true) : locSelects tc v' u act' l ts base = true := by
  cases l with
  | path p =>
    simp only [Loc.known] at same
    simpa only [locSelects, same] using hs
  | cover a t s crossed =>
    simp only [Loc.known] at same reached
    have h := cover_iff.mp hs
    refine cover_iff.mpr ?_
    rw [same]
    exact ⟨fun q hq => (h.1 q hq).imp_right (reached q (.inl hq)),
      fun b hb => (h.2 b hb).imp_left (·.imp_right (reached b (.inr ⟨b, hb, rfl⟩)))⟩

omit [DecidableEq Ty] in
/-- `selects_moved` of a selection outside every frozen value. -/
theorem selects_moved_outside {l : Loc Ty} {v' : Valuation} {u : Store} {act' : ActId}
    (same : concretize tc v' u act' l.known = concretize tc v st act l.known)
    (out : ∀ q, q ∈ ts ∨ base.map RunBase.toPlace = some q → q.root.isFrozen = false)
    (hs : locSelects tc v st act l ts base = true) : locSelects tc v' u act' l ts base = true := by
  refine selects_moved same (fun q hq entered => ?_) hs
  have inside := entered.frozen
  rw [out q (hq.imp_right fun ⟨b, hb, eq⟩ => by rw [hb, ← eq]; rfl)] at inside
  cases inside

omit [DecidableEq Ty] in
/-- Every place and base of a selection outside every frozen value lies there. -/
theorem _root_.Kernel.RowSelection.Outside.all {w : RowSelection Ty} (out : w.Outside) :
    ∀ q, q ∈ w.targets ∨ w.held.base.map RunBase.toPlace = some q → q.root.isFrozen = false := by
  rintro q (hq | hq)
  · exact out.1 q hq
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact out.2 b hb

theorem under_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place} (nf : q.root.isFrozen = false)
    (h : Under (ovStep tc v st o s) q) : Under o q := by
  obtain ⟨x, hx, hxq⟩ := h
  have hc : s ≠ .content := by
    rintro rfl
    obtain ⟨y, hy, hyx⟩ := ov_cell_reach hx
    have frozen := ov_content_frozen (tc := tc) (val := v) (st := st) (o := o) hy
    rw [ov_frozen_covers (ov_covers_trans hyx hxq), frozen] at nf
    cases nf
  obtain ⟨y, hy, hyx⟩ := ov_step_cell hs hc hx
  exact ⟨y, hy, ov_covers_trans hyx hxq⟩

/-- What a step covers, the selection it steps from covers, frozen values
reached included. -/
theorem covered_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : Place}
    (h : Covered st (ovStep tc v st o s) q) : Covered st o q := by
  rcases h with under | entered
  · by_cases hc : s = .content
    · obtain ⟨x, hx, hxq⟩ := under
      obtain ⟨y, hy, hyx⟩ := ov_cell_reach hx
      rcases enter_step hs hy (ov_covers_trans hyx hxq) with ⟨p, _, cover⟩ | entered
      · subst hc
        cases o with
        | none => exact absurd hy ov_reach_none
        | some sel =>
          rw [ov_step_some] at hy
          rcases ov_content_shape (tc := tc) (val := v) (st := st) sel with e | ⟨p, k, rfl, held, e⟩ <;> rw [e] at hy
          · exact absurd hy ov_reach_none
          · rename_i mem
            exact .inl ⟨p, ov_cell_one.mpr rfl, by rw [← ov_reach_one.mp mem]; exact cover⟩
      · exact .inr entered
    · obtain ⟨x, hx, hxq⟩ := under
      obtain ⟨y, hy, hyx⟩ := ov_step_cell hs hc hx
      exact .inl ⟨y, hy, ov_covers_trans hyx hxq⟩
  · exact .inr (entered.back hs)

omit [DecidableEq Ty] in
/-- What an enclosed selection's steps start from lies under the outer one, or
in a frozen value reached from it, or is the outer range's own length part. -/
theorem enclosed_reach {o : Option Sel} {x : Sel} (h : EnclosesIn st o x.places x.base?) :
    ∀ p ∈ ovReach (some x), Covered st o p ∨ p ∈ ovReach o := by
  intro p hp
  cases x with
  | one q => exact .inl (h.1 p hp)
  | elems b es =>
    rcases ov_reach_elems.mp hp with hp | ⟨map, rfl⟩
    · exact .inl (h.1 p hp)
    · rcases h.2 b rfl with hb | ⟨es', rfl⟩
      · refine .inl ?_
        rcases hb with ⟨a, ha, cover⟩ | ⟨a, ha, inner⟩
        · exact .inl ⟨a, ha, ov_covers_trans cover (ov_covers_below b.toPlace _)⟩
        · exact .inr ⟨a, ha, inner.under (ov_covers_below b.toPlace _)⟩
      · exact .inr (ov_reach_elems.mpr (.inr ⟨map, rfl⟩))

omit [DecidableEq Ty] in
/-- What an enclosed selection covers, the outer one covers. -/
theorem Covered.enclosed {o : Option Sel} {x : Sel} (h : EnclosesIn st o x.places x.base?) {w : Place}
    (hw : Covered st (some x) w) : Covered st o w := by
  rcases hw with ⟨z, hz, cover⟩ | ⟨p, hp, inner⟩
  · have top : Covered st o z := by
      rcases hz with hz | ⟨b, es, n, eq, map, rfl⟩
      · exact h.1 z hz
      · cases eq
        rcases h.2 b rfl with (⟨u, hu, cov⟩ | ⟨u, hu, inner⟩) | ⟨es', eq'⟩
        · exact .inl ⟨u, hu, ov_covers_trans cov (ov_covers_below b.toPlace _)⟩
        · exact .inr ⟨u, hu, inner.under (ov_covers_below b.toPlace _)⟩
        · exact .inl ⟨_, .inr ⟨b, es', n, eq', map, rfl⟩, ov_covers_refl _⟩
    rcases top with ⟨u, hu, above⟩ | ⟨u, hu, inner⟩
    · exact .inl ⟨u, hu, ov_covers_trans above cover⟩
    · exact .inr ⟨u, hu, inner.under cover⟩
  · rcases enclosed_reach h p hp with (under | ⟨a, ha, first⟩) | mem
    · obtain ⟨a, ha, cover⟩ := under.reach
      exact .inr ⟨a, ha, inner.above cover⟩
    · exact .inr ⟨a, ha, first.trans inner⟩
    · exact .inr ⟨p, mem, inner⟩

/-- A new range starts at a selected place. A subrange retains its base
even if it selects no elements. -/
theorem base_kept {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : RunBase} {xs : List Place}
    (e : ovStep tc v st o s = some (.elems q xs)) : UnderBase o q := by
  cases o with
  | none => cases e
  | some sel =>
    rw [ov_step_some] at e
    cases sel with
    | one p =>
      by_cases hc : s = .content
      · subst hc
        rcases ov_content_shape (tc := tc) (val := v) (st := st) (.one p) with h | ⟨_, _, _, _, h⟩ <;>
          rw [h] at e <;> cases e
      rcases ov_one_shape (tc := tc) (val := v) (st := st) p s hs hc with
        h | ⟨_, _, h⟩ | ⟨_, _, h, _⟩ <;> rw [h] at e <;> cases e
      exact .inl (.of_mem (ov_mem_one.mpr rfl) (ov_covers_refl _))
    | elems p ps =>
      rcases ov_elems_shape (tc := tc) (val := v) (st := st) p ps s hs with
        h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at e <;> cases e
      exact .inr ⟨_, rfl⟩

theorem base_step {o : Option Sel} {s : StepR Ty} (hs : s ≠ .deref) {q : RunBase} (nf : q.root.isFrozen = false)
    (h : UnderBase (ovStep tc v st o s) q) : UnderBase o q := by
  rcases h with h | ⟨xs, e⟩
  · exact .inl (under_step hs nf h)
  · exact base_kept hs e

theorem enclose_prefix (ss : List (StepR Ty)) (o : Option Sel)
    (hd : ∀ s ∈ ss, s ≠ .deref)
    (h : Encloses (ss.foldl (ovStep tc v st) o) ts base) : Encloses o ts base := by
  induction ss generalizing o with
  | nil => exact h
  | cons s ss ih =>
    have h' := ih (ovStep tc v st o s) (fun x hx => hd x (by simp [hx])) h
    have hs := hd s (by simp)
    exact ⟨fun q hq nf => under_step hs nf (h'.1 q hq nf), fun q hq nf => base_step hs nf (h'.2 q hq nf)⟩

omit [DecidableEq Ty] in
/-- A walk encloses what is captured of it. -/
theorem encloses_of_capture {steps : List (StepR Ty)} {walk : Sel}
    (cap : walk.matchesCapture steps ts base = true) : Encloses (some walk) ts base := by
  cases walk with
  | one q =>
    simp [Sel.matchesCapture] at cap
    obtain ⟨rfl, rfl⟩ := cap
    exact ⟨fun x hx _ => .of_mem hx (ov_covers_refl x), fun _ e => by cases e⟩
  | elems b es =>
    have hb : base = some b := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cap).2
    have hprefix := Sel.matchesCapture_prefix (x := .elems b ts) (walk := .elems b es)
      (steps := steps) (by simpa only [Sel.places, Sel.base?, ← hb] using cap)
    refine ⟨fun x hx _ => .of_mem (hprefix.places_subset hx) (ov_covers_refl x), fun q hq _ => ?_⟩
    rw [hb] at hq
    cases hq
    exact .inr ⟨_, rfl⟩

/-- Steps that enter a frozen object's value enclose nothing outside one. -/
theorem no_content {ss : List (StepR Ty)} {o : Option Sel} (hd : ∀ s ∈ ss, s ≠ .deref)
    (h : Encloses (ss.foldl (ovStep tc v st) o) ts base)
    {q : Place} (hq : q ∈ ts ∨ base.map RunBase.toPlace = some q) (nf : q.root.isFrozen = false) :
    .content ∉ ss := by
  intro mem
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  rw [List.foldl_append, List.foldl_cons] at h
  have h := enclose_prefix post _ (fun s hs => hd s (by simp [hs])) h
  generalize pre.foldl (ovStep tc v st) o = z at h
  have no {q : Place} (nf : q.root.isFrozen = false) (u : Under (ovStep tc v st z .content) q) : False := by
    obtain ⟨p, hp, cover⟩ := u.reach
    have inside := ov_content_frozen (tc := tc) (val := v) (st := st) (o := z) hp
    rw [← ov_frozen_covers cover, nf] at inside
    cases inside
  rcases hq with hq | hq
  · exact no nf (h.1 q hq nf)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hq
    rcases h.2 b hb nf with u | ⟨es, eq⟩
    · exact no nf u
    · cases z with
      | none => cases eq
      | some sel =>
        rw [ov_step_some] at eq
        rcases ov_content_shape (tc := tc) (val := v) (st := st) sel with e | ⟨_, _, _, _, e⟩ <;>
          rw [e] at eq <;> cases eq

/-- What a selection encloses, one that encloses the selection does. -/
theorem EnclosesIn.trans {o : Option Sel} {x : Sel} (h : EnclosesIn st o x.places x.base?)
    (inner : EnclosesIn st (some x) ts base) : EnclosesIn st o ts base := by
  refine ⟨fun q hq => Covered.enclosed h (inner.1 q hq), fun q hq => ?_⟩
  rcases inner.2 q hq with covered | ⟨es, eq⟩
  · exact .inl (Covered.enclosed h covered)
  · cases eq
    exact h.2 q rfl

/-- `enclose_prefix` with the places in frozen values. -/
theorem enclosed_prefix (ss : List (StepR Ty)) (o : Option Sel)
    (hd : ∀ s ∈ ss, s ≠ .deref)
    (h : EnclosesIn st (ss.foldl (ovStep tc v st) o) ts base) : EnclosesIn st o ts base := by
  induction ss generalizing o with
  | nil => exact h
  | cons s ss ih =>
    have h' := ih (ovStep tc v st o s) (fun x hx => hd x (by simp [hx])) h
    have hs := hd s (by simp)
    refine ⟨fun q hq => covered_step hs (h'.1 q hq), fun q hq => ?_⟩
    rcases h'.2 q hq with h | ⟨xs, e⟩
    · exact .inl (covered_step hs h)
    · exact (base_kept hs e).imp_left .inl

omit [DecidableEq Ty] in
theorem bounded_prefix {p : RPlace Ty} {pr : Query Ty → Bool}
    (hr : a.root = p.root) (hp : a.steps <+: p.steps)
    (hb : boundedIn pr p = true) : boundedIn pr a = true := by
  obtain ⟨rest, he⟩ := hp
  simp only [boundedIn, List.all_eq_true, List.mem_range] at hb ⊢
  intro i hi
  have h := hb i (by rw [← he, List.length_append]; omega)
  have ht : p.take i = a.take i := by
    simp [RPlace.take, hr, ← he, List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hi' : p.steps[i]? = a.steps[i]? := by
    rw [← he, List.getElem?_append_left hi]
  rw [hi', ht] at h
  exact h

omit [DecidableEq Ty] in
theorem shaped_prefix {p : RPlace Ty}
    (hr : a.root = p.root) (hp : a.steps <+: p.steps)
    (hb : shapedAlong tc v st act p = true) : shapedAlong tc v st act a = true := by
  obtain ⟨rest, he⟩ := hp
  simp only [shapedAlong, List.all_eq_true, List.mem_range] at hb ⊢
  intro i hi
  have h := hb i (by rw [← he, List.length_append]; omega)
  have ht : p.take i = a.take i := by
    simp [RPlace.take, hr, ← he, List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hi' : p.steps[i]? = a.steps[i]? := by
    rw [← he, List.getElem?_append_left hi]
  rw [hi', ht] at h
  exact h

/-- What one path crossed another has too. -/
structure _root_.Kernel.Crossed.Within (a b : Crossed) : Prop where
  measure : a.measure = true → b.measure = true
  content : a.content = true → b.content = true

theorem _root_.Kernel.Crossed.Within.refl (a : Crossed) : a.Within a := ⟨id, id⟩

/-- Shortening a location to a cover gives it the identity of the
destination head and holder, and the cover keeps what the location
crossed. The predicate need only survive that identity. -/
def StableAt (t : Nat × String) (P : Loc Ty → Prop) : Prop :=
  ∀ {l : Loc Ty} {p : RPlace Ty} {crossed : Crossed}, P l → p.root = l.known.root →
    p.steps <+: l.known.steps → l.crossed.Within crossed → P (.cover p t [] crossed)

/-- A location predicate that survives shortening at every identity. -/
def Stable (P : Loc Ty → Prop) : Prop := ∀ {t}, StableAt t P

theorem stable_holds (tc : TypeCells Ty) (v : Valuation) (st : Store) (act : ActId)
    (ts : List Place) (base : Option RunBase) :
    Stable (fun l => Resolved l ∧ locHolds tc v st act l ts base = true) := by
  intro t l p _ h hr hp _
  have hd := h.1
  obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.mp h.2
  have hen := enclosed_of_selects hs
  obtain ⟨bound, shape⟩ := Bool.and_eq_true_iff.mp hb
  have hbp := Bool.and_eq_true_iff.mpr ⟨bounded_prefix hr hp (pr := fun q => q.holds tc v st act) bound,
    shaped_prefix hr hp shape⟩
  obtain ⟨rest, he⟩ := hp
  unfold Resolved at hd
  rw [← he] at hd
  refine ⟨fun s hx => hd s (List.mem_append.mpr (.inl hx)), Bool.and_eq_true_iff.mpr ⟨cover_iff.mpr ?_, hbp⟩⟩
  unfold concretize at hen
  rw [← he, List.foldl_append, ← hr] at hen
  exact enclosed_prefix (tc := tc) (v := v) (st := st) rest (concretize tc v st act p)
    (fun s hx => hd s (List.mem_append.mpr (.inr hx))) hen

end

/-! ## A contribution keeps a witness from either input -/

def Has (P : Loc Ty → Prop) (xs : List (Loc Ty)) : Prop := ∃ l ∈ xs, P l

theorem common_pre (xs ys : List (StepR Ty)) :
    commonPrefix xs ys <+: xs ∧ commonPrefix xs ys <+: ys := by
  induction xs generalizing ys with
  | nil => simp [commonPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [commonPrefix]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        obtain ⟨⟨us, hu⟩, ⟨vs, hv⟩⟩ := ih ys
        simp only [commonPrefix, beq_self_eq_true, ↓reduceIte]
        exact ⟨⟨us, by simp only [List.cons_append, hu]⟩, ⟨vs, by simp only [List.cons_append, hv]⟩⟩
      · simp [commonPrefix, h]

def anchor (xs : List (Loc Ty)) (steps : List (StepR Ty)) :=
  xs.foldl (fun pre l => commonPrefix pre l.known.steps) steps

theorem anchor_pre (xs : List (Loc Ty)) (steps : List (StepR Ty)) :
    anchor xs steps <+: steps ∧ ∀ l ∈ xs, anchor xs steps <+: l.known.steps := by
  induction xs generalizing steps with
  | nil => simp [anchor]
  | cons x xs ih =>
    obtain ⟨hl, hr⟩ := common_pre steps x.known.steps
    obtain ⟨hp, h⟩ := ih (commonPrefix steps x.known.steps)
    refine ⟨hp.trans hl, ?_⟩
    intro l hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp.trans hr
    · exact h l hm

omit [DecidableEq Ty] in
theorem known_root (l : Loc Ty) : l.known.root = l.root := by cases l <;> rfl

omit [DecidableEq Ty] in
theorem asOwn_stable {P : Loc Ty → Prop} (t : Nat × String) (hs : StableAt t P) {l : Loc Ty} (h : P l) :
    P (l.asOwn t) := by
  cases l <;> first | exact h | exact hs h rfl (List.prefix_refl _) (.refl _)

omit [DecidableEq Ty] in
/-- A cover of a location has crossed what the location crossed. -/
theorem crossed_of {l : Loc Ty} {xs : List (Loc Ty)} {z : Loc Ty} (h : z = l ∨ z ∈ xs) :
    z.crossed.Within (l.crossed.or (crossedAny xs)) := by
  rcases h with rfl | mem
  · exact ⟨fun e => Bool.or_eq_true_iff.mpr (.inl e), fun e => Bool.or_eq_true_iff.mpr (.inl e)⟩
  · exact ⟨fun e => Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨z, mem, e⟩)),
      fun e => Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨z, mem, e⟩))⟩

theorem contribute_has {P : Loc Ty → Prop} (t : Nat × String) (hs : StableAt t P)
    (xs : List (Loc Ty)) (l : Loc Ty) (h : Has P xs ∨ P l) : Has P (contribute t xs l) := by
  unfold contribute
  split
  · exact h.elim id (fun hl => ⟨l, by simpa using ‹xs.contains l = true›, hl⟩)
  let same := xs.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
    (l.crossed.or (crossedAny same))
  change Has P (if same.isEmpty then xs ++ [l.asOwn t] else
    if same == [cov] then xs else xs.filter (·.root != l.root) ++ [cov])
  split
  · rcases h with ⟨x, hx, hpx⟩ | hl
    · exact ⟨x, List.mem_append.mpr (.inl hx), hpx⟩
    · exact ⟨l.asOwn t, by simp, asOwn_stable t hs hl⟩
  have hc : P cov ∨ ∃ x ∈ xs, x.root ≠ l.root ∧ P x := by
    obtain ⟨ha, hall⟩ := anchor_pre same l.known.steps
    rcases h with ⟨x, hx, hpx⟩ | hl
    · by_cases he : x.root = l.root
      · have hm : x ∈ same := List.mem_filter.mpr ⟨hx, by simp [he]⟩
        exact .inl (hs hpx (by simp [known_root, he]) (hall x hm) (crossed_of (.inr hm)))
      · exact .inr ⟨x, hx, he, hpx⟩
    · exact .inl (hs hl (known_root l).symm ha (crossed_of (.inl rfl)))
  split
  · rename_i he
    rcases hc with hcov | ⟨x, hx, _, hpx⟩
    · have hm : cov ∈ same := by rw [eq_of_beq he]; simp
      exact ⟨cov, (List.mem_filter.mp hm).1, hcov⟩
    · exact ⟨x, hx, hpx⟩
  · rcases hc with hcov | ⟨x, hx, hne, hpx⟩
    · exact ⟨cov, by simp, hcov⟩
    · exact ⟨x, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx, by simp [hne]⟩)), hpx⟩

theorem fold_has {P : Loc Ty → Prop} (t : Nat × String) (hs : StableAt t P)
    (xs ys : List (Loc Ty)) (h : Has P xs ∨ Has P ys) : Has P (ys.foldl (contribute t) xs) := by
  induction ys generalizing xs with
  | nil => simpa [Has] using h
  | cons y ys ih =>
    apply ih
    rcases h with h | ⟨x, hx, hp⟩
    · exact .inl (contribute_has t hs xs y (.inl h))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (contribute_has t hs xs _ (.inr hp))
    · exact .inr ⟨x, hx, hp⟩

theorem contribute_root (t : Nat × String) (cur : List (Loc Ty)) (l : Loc Ty) :
    ∀ z ∈ contribute t cur l, z ∈ cur ∨ z.root = l.root := by
  intro z hz
  unfold contribute at hz
  split at hz
  · exact .inl hz
  let same := cur.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
    (l.crossed.or (crossedAny same))
  change z ∈ (if same.isEmpty then cur ++ [l.asOwn t] else
    if same == [cov] then cur else cur.filter (·.root != l.root) ++ [cov]) at hz
  split at hz
  · rcases List.mem_append.mp hz with h | h
    · exact .inl h
    · exact .inr (by rw [List.mem_singleton.mp h]; cases l <;> rfl)
  split at hz
  · exact .inl hz
  · rcases List.mem_append.mp hz with h | h
    · exact .inl (List.mem_filter.mp h).1
    · rw [List.mem_singleton.mp h]
      exact .inr rfl

theorem fold_root (t : Nat × String) (rs : List (Loc Ty)) :
    ∀ (ls : List (Loc Ty)) (z : Loc Ty), z ∈ rs.foldl (contribute t) ls → z ∈ ls ∨ ∃ l ∈ rs, z.root = l.root := by
  induction rs with
  | nil => exact fun _ _ hz => .inl hz
  | cons r rs ih =>
    intro ls z hz
    rcases ih _ z hz with h | ⟨l, hl, he⟩
    · rcases contribute_root t ls r z h with h' | h'
      · exact .inl h'
      · exact .inr ⟨r, List.mem_cons_self, h'⟩
    · exact .inr ⟨l, List.mem_cons_of_mem _ hl, he⟩

/-- A contribution leaves one location of each root where there was at most
one [REF-1]. -/
theorem contribute_one (t : Nat × String) {ls : List (Loc Ty)} (h : (ls.map Loc.root).Nodup) (l : Loc Ty) :
    ((contribute t ls l).map Loc.root).Nodup := by
  have push : ∀ {rs : List (Loc Ty)} {z : Loc Ty}, (rs.map Loc.root).Nodup →
      (∀ u ∈ rs, u.root ≠ z.root) → ((rs ++ [z]).map Loc.root).Nodup := by
    intro rs z hr fresh
    rw [List.map_append, List.map_singleton]
    refine List.nodup_append.mpr ⟨hr, by simp, ?_⟩
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_singleton.mp hj]
    exact fresh u hu
  unfold contribute
  split
  · exact h
  let same := ls.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
    (l.crossed.or (crossedAny same))
  change ((if same.isEmpty then ls ++ [l.asOwn t] else
    if same == [cov] then ls else ls.filter (·.root != l.root) ++ [cov]).map Loc.root).Nodup
  split
  · rename_i he
    apply push h
    intro z hz eq
    have hr : (l.asOwn t).root = l.root := by cases l <;> rfl
    have hm : z ∈ same := List.mem_filter.mpr ⟨hz, by simp [eq, hr]⟩
    rw [List.isEmpty_iff.mp he] at hm
    contradiction
  split
  · exact h
  · apply push (h.sublist (List.filter_sublist.map _))
    intro z hz
    exact bne_iff_ne.mp (List.mem_filter.mp hz).2

theorem fold_one (t : Nat × String) (rs : List (Loc Ty)) {ls : List (Loc Ty)} (h : (ls.map Loc.root).Nodup) :
    ((rs.foldl (contribute t) ls).map Loc.root).Nodup := by
  induction rs generalizing ls with
  | nil => exact h
  | cons r rs ih => exact ih (contribute_one t h r)

omit [DecidableEq Ty] in
theorem one_of_root {ls : List (Loc Ty)} (h : (ls.map Loc.root).Nodup) {a b : Loc Ty} (ha : a ∈ ls)
    (hb : b ∈ ls) (same : a.root = b.root) : a = b := by
  induction ls with
  | nil => cases ha
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · rw [ea, eb]
    · exact (h.1 (List.mem_map.mpr ⟨b, hb, by rw [← same, ea]⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨a, ha, by rw [same, eb]⟩)).elim
    · exact ih h.2 ha hb

def HasSet (P : Loc Ty → Prop) (ds : List (SelectionDep Ty)) : Prop :=
  ∃ d ∈ ds, P d.selector

/-- A pair of the joined key sets has a place of the join, and the target of a
pair whose key set has its root. -/
theorem joinSelectors_mem {t : Nat × String} {ds : List (SelectionDep Ty)} {d : SelectionDep Ty}
    (h : d ∈ joinSelectors t ds) :
    d.selector ∈ (ds.map (·.selector)).foldl (contribute t) [] ∧
      ∃ u ∈ ds, d.target = u.target ∧ d.selector.root = u.selector.root := by
  obtain ⟨u, hu, hd⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
  obtain ⟨hk, hr⟩ := List.mem_filter.mp hk
  exact ⟨hk, u, hu, rfl, by simpa using hr⟩

theorem joinSelectors_has {P : Loc Ty → Prop} {t : Nat × String} (hs : StableAt t P)
    {ds : List (SelectionDep Ty)} (h : HasSet P ds) : HasSet P (joinSelectors t ds) := by
  obtain ⟨d, hd, hp⟩ := h
  obtain ⟨k, hk, hpk⟩ := fold_has t hs [] (ds.map (·.selector))
    (.inr ⟨d.selector, List.mem_map.mpr ⟨d, hd, rfl⟩, hp⟩)
  rcases fold_root t _ _ k hk with hn | ⟨_, hu, hr⟩
  · cases hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  exact ⟨⟨e.target, k⟩, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e, he,
    List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨hk, by simp [hr]⟩, rfl⟩⟩), hpk⟩

theorem summarize_has {P : Loc Ty → Prop} {t : Nat × String} (hs : StableAt t P)
    (xs : List (Loc Ty)) (l : Loc Ty) (same : ∀ x ∈ xs, x.root = l.root)
    (h : Has P xs ∨ P l) : P (summarizePart t xs l) := by
  unfold summarizePart
  split
  · rename_i emp
    have e : xs = [] := by simpa using emp
    apply asOwn_stable _ hs
    simpa [e, Has] using h
  split
  · rename_i hall
    rcases h with ⟨x, hx, hp⟩ | hp
    · exact (eq_of_beq (List.all_eq_true.mp hall x hx)) ▸ hp
    · exact hp
  obtain ⟨pre, members⟩ := anchor_pre xs l.known.steps
  rcases h with ⟨x, hx, hp⟩ | hp
  · exact hs hp (by simp [known_root, same x hx]) (members x hx) (crossed_of (.inr hx))
  · exact hs hp (known_root l).symm pre (crossed_of (.inl rfl))

/-- A summary groups pairs by both roots. Every selector witness remains
in its own group, even if the selected targets of two groups coincide. -/
theorem contributeDep_has {P : Loc Ty → Prop} (k : Nat) (name : String)
    (hs : StableAt (k, "$keys" ++ name) P) (xs : List (SelectionDep Ty)) (d : SelectionDep Ty)
    (h : HasSet P xs ∨ P d.selector) : HasSet P (contributeDep k name xs d) := by
  unfold contributeDep
  split
  · exact h.elim id (fun hp => ⟨d, by simpa using ‹xs.contains d = true›, hp⟩)
  let same := xs.filter d.matchesRoots
  let pair := d.summary k name same
  change HasSet P (if same == [pair] then xs else xs.filter (fun x => !d.matchesRoots x) ++ [pair])
  have hc : P pair.selector ∨ ∃ x ∈ xs, d.matchesRoots x = false ∧ P x.selector := by
    have summarize : Has P (same.map (·.selector)) ∨ P d.selector → P pair.selector := by
      intro witness
      refine summarize_has hs _ d.selector ?_ witness
      intro loc hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact eq_of_beq (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
    rcases h with ⟨x, hx, hp⟩ | hp
    · cases he : d.matchesRoots x with
      | false => exact .inr ⟨x, hx, he, hp⟩
      | true =>
        have hm : x ∈ same := List.mem_filter.mpr ⟨hx, he⟩
        exact .inl (summarize (.inl ⟨x.selector, List.mem_map.mpr ⟨x, hm, rfl⟩, hp⟩))
    · exact .inl (summarize (.inr hp))
  split
  · rename_i he
    rcases hc with hp | ⟨x, hx, _, hp⟩
    · have hm : pair ∈ same := by rw [eq_of_beq he]; simp
      exact ⟨pair, (List.mem_filter.mp hm).1, hp⟩
    · exact ⟨x, hx, hp⟩
  · rcases hc with hp | ⟨x, hx, he, hp⟩
    · exact ⟨pair, by simp, hp⟩
    · exact ⟨x, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨hx, by simp [he]⟩)), hp⟩

theorem fold_dep_has {P : Loc Ty → Prop} (k : Nat) (name : String)
    (hs : StableAt (k, "$keys" ++ name) P) (xs ys : List (SelectionDep Ty))
    (h : HasSet P xs ∨ HasSet P ys) : HasSet P (ys.foldl (contributeDep k name) xs) := by
  induction ys generalizing xs with
  | nil => simpa [HasSet] using h
  | cons y ys ih =>
    apply ih
    rcases h with h | ⟨x, hx, hp⟩
    · exact .inl (contributeDep_has k name hs xs y (.inl h))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (contributeDep_has k name hs xs _ (.inr hp))
    · exact .inr ⟨x, hx, hp⟩

end Joins

namespace Joins

/-! ## Facts of the states built by the pass -/

variable {Ty : Type}

theorem fold_inv {α β : Type} {xs : List α} {f : β → α → β} (I : β → Prop) {init : β}
    (hi : I init) (step : ∀ y, I y → ∀ x ∈ xs, I (f y x)) : I (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (step init hi x (by simp)) (fun y hy z hz => step y hy z (by simp [hz]))

/-- Reference formation can introduce a local root only from a name written
in the body. The pass preserves any restriction on these names, including
exclusion of the machine's temporary bindings. -/
def Allowed (allow : String → Prop) (r : SRoot) := ∀ x, r = .binding x → allow x

/-- Reference locations start at parameter targets or at the root of
a formation. Joins and loop summaries retain those roots. -/
def FormationRoot (allow : SRoot → Prop) : Ev Ty → Prop
  | .formRef _ p | .formRange _ p .. | .formEntries _ p .. | .selectRef p .. => allow p.root
  | .atomicBegin x .. => allow (.state x)
  | _ => True

def PartFree (steps : List (StepR Ty)) : Prop :=
  ∀ t part, .part t part ∉ steps

theorem PartFree.subset {as bs : List (StepR Ty)} (h : PartFree bs) (hs : as ⊆ bs) :
    PartFree as := fun t part hm => h t part (hs hm)

theorem PartFree.append {as bs : List (StepR Ty)} (ha : PartFree as) (hb : PartFree bs) :
    PartFree (as ++ bs) := fun t part hm => (List.mem_append.mp hm).elim (ha t part) (hb t part)

def SuffixPartFree : Loc Ty → Prop
  | .path _ => True
  | .cover _ _ ss _ => PartFree ss

structure PathFacts (allow : SRoot → Prop) (l : Loc Ty) : Prop where
  known : Resolved l
  root : allow l.root
  suffix : l.suffixResolved
  knownParts : PartFree l.known.steps
  suffixParts : SuffixPartFree l

def Paths (allow : SRoot → Prop) (xs : List (Loc Ty)) :=
  ∀ l ∈ xs, PathFacts allow l

structure Holders (allow : SRoot → Prop) (xs : List (Holder Ty)) : Prop where
  unique : ∀ x ∈ xs, ∀ y ∈ xs, x.name = y.name → x = y
  paths : ∀ x ∈ xs, Paths allow x.targets

def Scoped (a : AState Ty) := ∀ x ∈ a.live, x ∈ a.scope

structure Good (allow : SRoot → Prop) (a : AState Ty) : Prop where
  liveScope : Scoped a
  liveNodup : a.live.Nodup
  holders : Holders allow a.holders

variable {allow : SRoot → Prop}
variable {xs ys : List (Holder Ty)} {a : AState Ty}

theorem no_holders : Holders allow ([] : List (Holder Ty)) :=
  ⟨by simp, by simp⟩

theorem Holders.lookup (hx : Holders allow xs) {x : Holder Ty} (hm : x ∈ xs) :
    xs.find? (·.name == x.name) = some x := by
  cases h : xs.find? (·.name == x.name) with
  | none => have hn := List.find?_eq_none.mp h x hm; simp at hn
  | some y => exact congrArg some (hx.unique y (List.mem_of_find?_eq_some h) x hm
      (by simpa using List.find?_some h))

theorem Holders.filter (hx : Holders allow xs) (p : Holder Ty → Bool) : Holders allow (xs.filter p) :=
  ⟨fun x h y g => hx.unique x (List.mem_filter.mp h).1 y (List.mem_filter.mp g).1,
   fun x h => hx.paths x (List.mem_filter.mp h).1⟩

theorem Holders.map (hx : Holders allow xs) {f : Holder Ty → Holder Ty}
    (hf : ∀ x ∈ xs, (f x).name = x.name ∧ Paths allow (f x).targets) : Holders allow (xs.map f) := by
  constructor
  · intro x h y g he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp g
    rw [(hf u hu).1, (hf w hw).1] at he
    exact congrArg f (hx.unique u hu w hw he)
  · intro x h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact (hf u hu).2

theorem Holders.append (hx : Holders allow xs) (hy : Holders allow ys)
    (hd : ∀ x ∈ xs, ∀ y ∈ ys, x.name ≠ y.name) : Holders allow (xs ++ ys) := by
  constructor
  · intro x h y g he
    rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp g with g | g
    · exact hx.unique x h y g he
    · exact absurd he (hd x h y g)
    · exact absurd he.symm (hd y g x h)
    · exact hy.unique x h y g he
  · intro x h
    exact (List.mem_append.mp h).elim (hx.paths x) (hy.paths x)

theorem empty_good : Good allow ({} : AState Ty) := ⟨by simp [Scoped], by simp, no_holders⟩

theorem Good.bind (ha : Good allow a) (x : String) : Good allow (a.bind x) := by
  refine ⟨?_, ?_, ha.holders⟩
  · intro y hy
    have h := ha.liveScope y
    by_cases hl : x ∈ a.live <;> by_cases hs : x ∈ a.scope <;>
      simp [AState.bind, hl, hs] at hy ⊢ <;> grind
  · by_cases h : x ∈ a.live
    · simpa [AState.bind, h] using ha.liveNodup
    simp only [AState.bind, List.contains_iff_mem, ite_eq_right h]
    refine List.nodup_append.mpr ⟨ha.liveNodup, by simp, ?_⟩
    intro y hy z hz he
    exact h ((he.trans (List.mem_singleton.mp hz)) ▸ hy)

theorem Good.kill (ha : Good allow a) (x : String) : Good allow (a.kill x) :=
  ⟨fun y h => ha.liveScope y (List.mem_of_mem_erase h),
    List.Pairwise.sublist List.erase_sublist ha.liveNodup, ha.holders⟩

theorem Good.exit (ha : Good allow a) (ns : List String) : Good allow (a.exit ns) := by
  refine ⟨?_, List.Pairwise.sublist List.filter_sublist ha.liveNodup, ha.holders.filter _⟩
  intro x hx
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨ha.liveScope x hm, hn⟩

theorem Good.bindRef (ha : Good allow a) (x : String) {ls : List (Loc Ty)} (hl : Paths allow ls)
    (subjects : RefSubjects Ty := {}) {capturedRange : Bool} {deps : List (SelectionDep Ty)} :
    Good allow (a.bindRef x ls subjects capturedRange deps) := by
  refine ⟨ha.liveScope, ha.liveNodup, (ha.holders.filter _).append ?_ ?_⟩
  · exact ⟨by simp, by simpa using hl⟩
  · intro u hu v hv
    have he := (List.mem_filter.mp hu).2
    rw [List.mem_singleton.mp hv]
    simpa using he

theorem entry_good (b : Body Ty) (params : ∀ x, allow (.refParam x)) : Good allow (entryState b) := by
  unfold entryState
  apply fold_inv (Good allow) empty_good
  rintro st hs ⟨x, t, m⟩ _
  cases m with
  | own => exact hs.bind x
  | ref =>
    apply hs.bindRef
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact ⟨by simp [Resolved, Loc.known], params _, trivial, by simp [PartFree, Loc.known], trivial⟩

variable [DecidableEq Ty]

theorem Good.invalidate (ha : Good allow a) (c : Ctx Ty) (e : InvEv (Loc Ty) String) (why : String) :
    Good allow (a.invalidate c e why) := by
  refine ⟨ha.liveScope, ha.liveNodup, ha.holders.map ?_⟩
  intro x hx
  split <;> exact ⟨rfl, ha.holders.paths x hx⟩

omit [DecidableEq Ty] in
theorem Good.withBoundWrites (ha : Good allow a) (ws : List (BoundWrite Ty)) :
    Good allow { a with boundWrites := ws } :=
  ⟨ha.liveScope, ha.liveNodup, ha.holders⟩

omit [DecidableEq Ty] in
theorem Good.recordWrite (ha : Good allow a) (ws : List (Loc Ty)) : Good allow (a.recordWrite ws) :=
  ha.withBoundWrites _

theorem Good.write (ha : Good allow a) (c : Ctx Ty) (p : RPlace Ty) : Good allow (writeEffect c a p) := by
  unfold writeEffect
  apply Good.recordWrite
  split
  · exact ha
  · exact fold_inv (Good allow) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.consume (ha : Good allow a) (c : Ctx Ty) (p : RPlace Ty) : Good allow (consumeEffect c a p) := by
  unfold consumeEffect
  split
  · exact ((ha.invalidate _ _ _).kill _).recordWrite _
  · apply Good.recordWrite
    exact fold_inv (Good allow) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.leaf (ha : Good allow a) (c : Ctx Ty) (l : Leaf Ty) : Good allow (useLeaf c a l).1 := by
  cases l with
  | lit => exact ha
  | use p sp =>
    simp only [useLeaf]
    split
    · exact ha
    · cases sp with
      | bare => exact ha
      | move =>
        cases consumeRejection c p <;>
          cases countedRejection c c.counted ((Kernel.resolve a p).map Loc.root) <;>
          first | exact ha | exact ha.consume c p

theorem Good.leaves (ha : Good allow a) (c : Ctx Ty) (ls : List (Leaf Ty)) : Good allow (useLeaves c a ls).1 := by
  unfold useLeaves
  apply fold_inv (fun pair : AState Ty × List OwnRejection => Good allow pair.1) ha
  rintro ⟨s, rs⟩ hs l _
  exact Good.leaf hs c l

theorem Good.window (ha : Good allow a) (c : Ctx Ty) (p : RPlace Ty) (w : Ty) (k : Loc Ty → Loc Ty → Bool) :
    Good allow (endWindowRefs c a p w k) := by
  unfold endWindowRefs
  apply Good.recordWrite
  exact fold_inv (Good allow) ha (fun _ h _ _ => h.invalidate _ _ _)

theorem Good.call (ha : Good allow a) (c : Ctx Ty) (args : List (Arg Ty)) (ws : List (RPlace Ty))
    (d : Option String) : Good allow (callStep c a args ws d).1 := by
  unfold callStep
  generalize he : args.foldl _ (a, ([] : List OwnRejection)) = z
  have hz : Good allow z.1 := by
    rw [← he]
    apply fold_inv (fun pair : AState Ty × List OwnRejection => Good allow pair.1) ha
    rintro ⟨s, rs⟩ hs arg _
    cases arg with
    | own l => exact Good.leaf hs c l
    | ref => exact hs
  cases z with
  | mk s rs =>
    have hw : Good allow (ws.foldl (writeEffect c) s) :=
      fold_inv (Good allow) (show Good allow s from hz) (fun _ h _ _ => h.write _ _)
    cases d <;> simp only
    · exact fold_inv (Good allow) hw (fun _ h _ _ => h.window _ _ _ _)
    · apply Good.bind
      apply Good.write
      exact fold_inv (Good allow) hw (fun _ h _ _ => h.window _ _ _ _)

theorem Good.pop (ha : Good allow a) (c : Ctx Ty) (p : RPlace Ty) (x : String) :
    Good allow (popStep c a p x).1 := by
  unfold popStep
  split
  · exact ha
  · split
    · exact ((ha.window _ _ _ _).write _ _).bind _
    · exact (((ha.recordWrite _).invalidate _ _ _).write _ _).bind _

omit [DecidableEq Ty] in
theorem resolved_extend {l : Loc Ty} {ss : List (StepR Ty)} (hl : Resolved l ∧ allow l.root)
    (hs : ∀ s ∈ ss, s ≠ .deref) : Resolved (l.extend ss) ∧ allow (l.extend ss).root := by
  cases l with
  | cover => exact hl
  | path p =>
    refine ⟨?_, hl.2⟩
    intro s h
    exact (List.mem_append.mp h).elim (hl.1 s) (hs s)

omit [DecidableEq Ty] in
theorem PathFacts.extend {l : Loc Ty} {ss : List (StepR Ty)} (hl : PathFacts allow l)
    (hs : ∀ s ∈ ss, s ≠ .deref) (hp : PartFree ss) : PathFacts allow (l.extend ss) := by
  obtain ⟨hd, hr⟩ := resolved_extend (l := l) (allow := allow) ⟨hl.known, hl.root⟩ hs
  cases l with
  | path => exact ⟨hd, hr, trivial, hl.knownParts.append hp, trivial⟩
  | cover _ _ suf _ =>
    exact ⟨hd, hr, fun hm => (List.mem_append.mp hm).elim hl.suffix (fun h => hs _ h rfl),
      hl.knownParts, PartFree.append hl.suffixParts hp⟩

theorem Good.resolve_placed (ha : Good allow a) {c : Ctx Ty} {p : RPlace Ty}
    (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hn : allow p.root) (hok : placeRejection c a p = none) : Paths allow (Kernel.resolve a p) := by
  have nd : ∀ s ∈ (writtenSteps c p).2, s ≠ .deref := by
    intro s hs e
    subst s
    simp [hs] at hd
  have parts : PartFree p.steps := by
    intro t part hm
    have named : namesPart p = true := List.any_eq_true.mpr ⟨.part t part, hm, rfl⟩
    simp [placeRejection, named] at hok
  unfold Kernel.resolve
  split
  · rename_i r rest hr he
    have hnd : ∀ s ∈ rest, s ≠ .deref := by
      intro s hs
      apply nd
      unfold writtenSteps
      rw [he]
      cases holderOf c p <;> simp [hs]
    split
    · rename_i g hg
      intro l hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact (ha.holders.paths g (List.mem_of_find?_eq_some hg) x hx).extend hnd
        (parts.subset (by rw [he]; intro _ hm; exact List.mem_cons_of_mem _ hm))
    · rename_i hg
      by_cases h : c.body.isRef r = true
      · unfold placeRejection at hok
        split at hok
        · contradiction
        · simp [holderOf, hr, he, h, hg] at hok
      · have : .deref ∈ (writtenSteps c p).2 := by simp [writtenSteps, holderOf, hr, he, h]
        exact absurd rfl (nd _ this)
  · rename_i other
    have hh : holderOf c p = none := by
      unfold holderOf
      split
      · exact False.elim (other _ _ ‹p.root = _› ‹p.steps = _›)
      · rfl
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact ⟨by simpa [Resolved, Loc.known, writtenSteps, hh] using nd, hn, trivial, parts, trivial⟩

theorem Good.resolve (ha : Good allow a) {c : Ctx Ty} {p : RPlace Ty}
    (hd : (!(writtenSteps c p).2.contains .deref) = true)
    (hn : allow p.root) (hok : accessRejection c a p = none) : Paths allow (Kernel.resolve a p) :=
  ha.resolve_placed hd hn (access_placed hok)

omit [DecidableEq Ty] in
/-- A place resolves to locations at its own root or at that of a location of
the reference it goes through. -/
theorem Good.resolve_root (ha : Good allow a) {p : RPlace Ty} (hn : allow p.root) {l : Loc Ty}
    (hl : l ∈ Kernel.resolve a p) : allow l.root := by
  unfold Kernel.resolve at hl
  split at hl
  · split at hl
    · rename_i h hh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      have he := (ha.holders.paths h (List.mem_of_find?_eq_some hh) y hy).root
      cases y <;> exact he
    · rw [List.mem_singleton.mp hl]
      exact hn
  · rw [List.mem_singleton.mp hl]
    exact hn

theorem Good.form (ha : Good allow a) {c : Ctx Ty} {p : RPlace Ty} (x : String)
    (hd : (!(writtenSteps c p).2.contains .deref) = true) (hn : allow p.root) :
    Good allow (formRef c a x p).1 := by
  unfold formRef
  split
  · exact ha
  · rename_i hok
    apply ha.bindRef (subjects := _)
    apply ha.resolve hd hn
    unfold formationRejection at hok
    split at hok
    · contradiction
    · split at hok
      · contradiction
      · assumption

theorem Good.range (ha : Good allow a) {c : Ctx Ty} {p : RPlace Ty} (x : String) (lo hi : Sym)
    (hd : (!(writtenSteps c p).2.contains .deref) = true) (hn : allow p.root) :
    Good allow (formRange c a x p lo hi).1 := by
  unfold formRange
  split
  · exact ha
  · rename_i t ht
    refine ha.form (c := c) (p := p.extend [.range t lo hi]) x ?_ hn
    cases p with
    | mk root steps =>
      cases steps with
      | nil => cases root <;> simp [writtenSteps, holderOf, RPlace.extend]
      | cons first rest =>
        have he : holderOf c (RPlace.extend ⟨root, first :: rest⟩ [.range t lo hi]) =
            holderOf c ⟨root, first :: rest⟩ := by cases root <;> cases first <;> rfl
        unfold writtenSteps at hd ⊢
        rw [he]
        cases hh : holderOf c ⟨root, first :: rest⟩ <;>
          simpa [hh, RPlace.extend, List.contains_append] using hd

theorem Good.event (ha : Good allow a) (c : Ctx Ty) (e : Ev Ty)
    (he : e.referentFormed c = true ∧ FormationRoot allow e) :
    Good allow (evStep c a e).1 := by
  cases e with
  | init => exact ((ha.leaves _ _).write _ _).bind _
  | assign p s =>
    have h := ha.leaves c s.leaves
    simp only [evStep]
    split <;> first | exact h | skip
    split <;> first | exact h | exact h.write _ _ | exact (h.bind _).write _ _
  | update p f args ws =>
    have h := ha.call c args ws none
    simp only [evStep]
    split
    · exact ha
    · split <;> first | exact h | exact h.write _ _
  | swap => simp only [evStep]; split <;> first | exact ha | exact ((ha.write _ _).write _ _).withBoundWrites _
  | read | test | storeRef | branch | transfer | join => exact ha
  | start _ args _ => exact ha.leaves c args
  | joinOne | input => exact (ha.write _ _).bind _
  | handle => exact (ha.write _ _).bind _
  | atomicBegin x hp gd =>
    simp only [evStep]
    refine ha.bindRef x fun l hl => ?_
    rw [List.mem_singleton.mp hl]
    exact ⟨fun s hs => by simp [Loc.known] at hs, he.2, trivial, by simp [PartFree, Loc.known], trivial⟩
  | atomicEnd => exact ha.invalidate _ _ _
  | formRef x p =>
    exact ha.form x he.1 he.2
  | formRange x p lo hi =>
    exact ha.range x lo hi he.1 he.2
  | formEntries x p keys i =>
    have hd : (!(writtenSteps c p).2.contains .deref) = true :=
      (Bool.and_eq_true_iff.mp he.1).1
    simp only [evStep]
    split
    · have hp : formationRejection c a p = none := by assumption
      unfold AState.bindEntries
      apply ha.bindRef (subjects := _)
      intro l hl
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      have ok : accessRejection c a p = none := by
        unfold formationRejection at hp
        split at hp
        · contradiction
        · split at hp <;> first | contradiction | assumption
      exact (ha.resolve (c := c) hd he.2 ok u hu).extend (by simp) (by simp [PartFree])
    all_goals exact ha
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact ha
    · rename_i hok
      unfold selectRef
      apply fold_inv (Good allow) ha
      rintro s hs ⟨x,i⟩ _
      apply hs.bindRef (subjects := _)
      intro l hl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
      exact (ha.resolve (c := c) he.1 he.2 hok y hy).extend (by simp) (by simp [PartFree])
  | select | destructure =>
    simp only [evStep]
    apply fold_inv (Good allow) (ha.leaf c _)
    exact fun _ h _ _ => (h.write _ _).bind _
  | call => exact ha.call _ _ _ _
  | ret s r => cases r <;> exact ha.leaves c ((s.map Src.leaves).getD [])
  | pop => exact ha.pop _ _ _
  | share => exact ((ha.leaves _ _).write _ _).bind _
  | close x y => exact ((ha.leaves c [.use (wholeOf y) .move]).write _ _).bind _
  | scopeExit => exact (ha.invalidate _ _ _).exit _

end Joins

namespace Joins

variable {allow : SRoot → Prop}
variable {Ty : Type} {xs ys : List (Holder Ty)} {x : Holder Ty}

theorem absent {name : String} (h : xs.find? (·.name == name) = none) :
    (!xs.any (·.name == name)) = true := by
  have := List.find?_eq_none.mp h
  simpa [List.any_eq_true] using this

theorem Holders.keep (hx : Holders allow xs) (hy : Holders allow ys) : Holders allow (keepHolders xs ys) := by
  let f := fun x : Holder Ty => (ys.find? (·.name == x.name)).getD x
  have hf : ∀ x ∈ xs, (f x).name = x.name ∧ Paths allow (f x).targets := by
    intro x hm
    unfold f
    cases h : ys.find? (·.name == x.name) with
    | none => exact ⟨rfl, hx.paths _ hm⟩
    | some y => exact ⟨by simpa using List.find?_some h, hy.paths _ (List.mem_of_find?_eq_some h)⟩
  apply (hx.map hf).append (hy.filter _)
  intro u hu y hm he
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp hu
  have ha : xs.any (·.name == y.name) = true :=
    List.any_eq_true.mpr ⟨x, h, by rw [← he, (hf x h).1]; simp⟩
  have := (List.mem_filter.mp hm).2
  simp [ha] at this

theorem kept (hy : Holders allow ys) (hm : x ∈ ys) : x ∈ keepHolders xs ys := by
  unfold keepHolders
  cases h : xs.find? (·.name == x.name) with
  | none => exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hm, absent h⟩))
  | some u =>
    have he : u.name = x.name := by simpa using List.find?_some h
    exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨u, List.mem_of_find?_eq_some h, by simp only [he, hy.lookup hm, Option.getD_some]⟩))

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem stable_resolved : Stable (Resolved (Ty := Ty)) := by
  intro t l p _ h _ hp _ s hs
  obtain ⟨tail, ht⟩ := hp
  exact h s (by rw [← ht]; exact List.mem_append.mpr (.inl hs))

omit [DecidableEq Ty] in
theorem asOwn_paths {l : Loc Ty} (h : PathFacts allow l) (t : Nat × String) :
    PathFacts allow (l.asOwn t) := by
  cases l with
  | path => exact h
  | cover =>
    exact ⟨h.known, h.root, by simp [Loc.asOwn, Loc.suffixResolved], h.knownParts,
      by simp [Loc.asOwn, SuffixPartFree, PartFree]⟩

theorem Paths.add {ls : List (Loc Ty)} (hl : Paths allow ls) {l : Loc Ty}
    (h : PathFacts allow l)
    (t : Nat × String) : Paths allow (contribute t ls l) := by
  unfold contribute
  split
  · exact hl
  let same := ls.filter (·.root == l.root)
  let cov : Loc Ty := .cover ⟨l.root, anchor same l.known.steps⟩ t []
    (l.crossed.or (crossedAny same))
  change Paths allow (if same.isEmpty then ls ++ [l.asOwn t] else
    if same == [cov] then ls else ls.filter (·.root != l.root) ++ [cov])
  split
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact hl z hm
    · rw [List.mem_singleton.mp hm]
      exact asOwn_paths h t
  split
  · exact hl
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact hl z (List.mem_filter.mp hm).1
    · rw [List.mem_singleton.mp hm]
      have hp := (anchor_pre same l.known.steps).1
      exact ⟨stable_resolved h.known (known_root l).symm hp (crossed_of (.inl rfl)), h.root,
        by simp [cov, Loc.suffixResolved], h.knownParts.subset hp.subset,
        by simp [cov, SuffixPartFree, PartFree]⟩

theorem Paths.fold {ls rs : List (Loc Ty)} (hl : Paths allow ls) (hr : Paths allow rs) (t : Nat × String) :
    Paths allow (rs.foldl (contribute t) ls) :=
  fold_inv (Paths allow) hl (fun _ h x hx => h.add (hr x hx) t)

theorem Holders.join (hx : Holders allow xs) (hy : Holders allow ys) : Holders allow (joinHolders xs ys) := by
  let f := fun a : Holder Ty => match ys.find? (·.name == a.name) with
    | some b => mergeHolder a b
    | none => unboundOnEdge a
  have hf : ∀ a ∈ xs, (f a).name = a.name ∧ Paths allow (f a).targets := by
    intro a ha
    unfold f
    cases h : ys.find? (·.name == a.name) with
    | none => exact ⟨rfl, hx.paths a ha⟩
    | some b =>
      refine ⟨rfl, ?_⟩
      intro l hm
      change l ∈ (a.targets ++ b.targets).eraseDups at hm
      exact (List.mem_append.mp (List.mem_eraseDups.mp hm)).elim (hx.paths _ ha l)
        (hy.paths b (List.mem_of_find?_eq_some h) l)
  let p := fun g : Holder Ty => !xs.any (·.name == g.name)
  have hys : Holders allow ((ys.filter p).map unboundOnEdge) :=
    (hy.filter p).map (fun g h => ⟨rfl, hy.paths g (List.mem_filter.mp h).1⟩)
  apply (hx.map hf).append hys
  intro x h y g he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp g
  have ha : xs.any (·.name == w.name) = true :=
    List.any_eq_true.mpr ⟨u, hu, by rw [← (hf u hu).1]; exact beq_iff_eq.mpr he⟩
  have := (List.mem_filter.mp hw).2
  simp [p, ha] at this

theorem holders_join {es : List (List (Holder Ty))} (h : ∀ xs ∈ es, Holders allow xs) :
    Holders allow (joinEdges es) := by
  cases es with
  | nil => exact no_holders
  | cons xs es =>
    exact fold_inv (Holders allow) (h xs (by simp)) (fun _ g ys hy => g.join (h ys (by simp [hy])))

/-- A property of a variable's locations that no location has too, and that a
contribution of one of its locations keeps, holds after they are joined into
the head's description (`Holder.joinEntering`). -/
theorem joinEntering_inv {I : List (Loc Ty) → Prop} (h : Nat) (rb : List String) (x : Holder Ty)
    (keep : I x.targets) (none : I [])
    (step : ∀ ls, I ls → ∀ l ∈ x.targets, I (contribute (h, x.name) ls l)) :
    I (x.joinEntering h rb).targets := by
  unfold Holder.joinEntering
  split
  · exact fold_inv I none step
  · exact keep

theorem Holders.entering (hx : Holders allow xs) (h : Nat) (rb : List String) :
    Holders allow (xs.map (Holder.joinEntering h rb)) := by
  apply hx.map
  intro x hm
  refine ⟨Holder.joinEntering_name h rb x, ?_⟩
  have hp := hx.paths x hm
  exact joinEntering_inv (I := Paths allow) h rb x hp (by simp [Paths])
    (fun _ hl l hm => hl.add (hp l hm) _)

theorem Holders.enter {live : List String} (hx : Holders allow xs) (hy : Holders allow ys) (j : Nat) :
    Holders allow (enterHolders j live xs ys) := by
  apply hx.map
  intro e he
  split
  · rename_i g hg
    exact ⟨rfl, (hx.paths e he).fold (hy.paths g (List.mem_of_find?_eq_some hg)) _⟩
  · exact ⟨rfl, hx.paths e he⟩

theorem Holders.keys (hx : Holders allow xs) (h : Nat) (rb : List String) :
    Holders allow (xs.map (Holder.joinKeySets h rb)) := by
  apply hx.map
  intro x hm
  exact ⟨Holder.joinKeySets_name h rb x, by rw [Holder.joinKeySets_targets]; exact hx.paths x hm⟩

theorem Holders.header (hx : Holders allow xs) (hy : Holders allow ys) (j : Nat)
    {bs : List (AState Ty)} (hb : ∀ b ∈ bs, Good allow b) : Holders allow (headerHolders xs ys j bs) := by
  apply hy.map
  intro g _
  unfold summarizeHolder
  apply fold_inv (fun acc : Holder Ty => acc.name = g.name ∧ Paths allow acc.targets)
  · cases h : xs.find? (·.name == g.name) with
    | none => exact ⟨rfl, by simp [Paths]⟩
    | some u => exact ⟨by simpa using List.find?_some h, hx.paths u (List.mem_of_find?_eq_some h)⟩
  · intro acc ha b hm
    refine ⟨ha.1, ha.2.fold ?_ _⟩
    intro l hl
    have hl' := (List.mem_filter.mp hl).1
    cases h : b.holders.find? (·.name == g.name) with
    | none => simp [h, unboundOnEdge] at hl'
    | some u =>
      rw [h] at hl'
      exact (hb b hm).holders.paths u (List.mem_of_find?_eq_some h) l hl'

omit [DecidableEq Ty] in
theorem headerStep_deref {h : Nat} {g : String} {r : SRoot} {pre : List StepTag} {s : StepR Ty}
    (he : s.atHeader h g r pre = .deref) : s = .deref := by
  cases s <;> simp_all [StepR.atHeader]

omit [DecidableEq Ty] in
theorem headerSteps_resolved (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)), (∀ s ∈ ss, s ≠ .deref) →
      ∀ s ∈ headerSteps h g r pre ss, s ≠ .deref
  | _, [], _ => by simp [headerSteps]
  | pre, s :: ss, hd => by
    intro x hx
    simp only [headerSteps, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact fun e => hd s List.mem_cons_self (headerStep_deref e)
    · exact headerSteps_resolved h g r (pre ++ [s.tag]) ss (fun y hy => hd y (List.mem_cons_of_mem _ hy)) x hx

omit [DecidableEq Ty] in
theorem headerSteps_partFree (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)), PartFree ss → PartFree (headerSteps h g r pre ss)
  | _, [], _ => by simp [headerSteps, PartFree]
  | pre, s :: ss, hs => by
    intro t part hm
    rcases List.mem_cons.mp hm with he | hm
    · have eq : s = .part t part := by cases s <;> simp_all [StepR.atHeader]
      exact hs t part (by simp [eq])
    · exact headerSteps_partFree h g r (pre ++ [s.tag]) ss
        (hs.subset (by intro _ mem; exact List.mem_cons_of_mem _ mem)) t part hm

omit [DecidableEq Ty] in
theorem known_atHeader (h : Nat) (g : String) (l : Loc Ty) : (l.atHeader h g).known = l.known.atHeader h g := by
  cases l <;> rfl

omit [DecidableEq Ty] in
theorem root_atHeader (h : Nat) (g : String) (l : Loc Ty) : (l.atHeader h g).root = l.root := by
  cases l <;> rfl

omit [DecidableEq Ty] in
theorem resolved_atHeader {h : Nat} {g : String} {l : Loc Ty} (hl : Resolved l) : Resolved (l.atHeader h g) := by
  unfold Resolved
  rw [known_atHeader]
  exact headerSteps_resolved h g _ [] _ hl

theorem Paths.atHeader {ls : List (Loc Ty)} (hl : Paths allow ls) (h : Nat) (g : String) :
    Paths allow ((ls.map (Loc.atHeader h g)).eraseDups) := by
  intro l hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
  have facts := hl u hu
  exact ⟨resolved_atHeader facts.known, by rw [root_atHeader]; exact facts.root,
    by cases u <;> simp [Loc.atHeader, Loc.suffixResolved],
    by rw [known_atHeader]; exact headerSteps_partFree h g _ [] _ facts.knownParts,
    by cases u <;> simp [Loc.atHeader, SuffixPartFree, PartFree]⟩

/-- A loop head's conversion of the reference variables it may rebind
(`Holder.atHeader`) keeps each variable's name and its locations' resolution
and roots. -/
theorem Holders.atHeader (hx : Holders allow xs) (h : Nat) (rb : List String) :
    Holders allow (xs.map (Holder.atHeader h rb)) := by
  apply hx.map
  intro x hm
  refine ⟨Holder.atHeader_name h rb x, ?_⟩
  unfold Holder.atHeader
  split
  · exact (hx.paths x hm).atHeader h x.name
  · exact hx.paths x hm

theorem Good.atHeader {a : AState Ty} (ha : Good allow a) (h : Nat) (rb : List String) :
    Good allow (a.atHeader h rb) :=
  ⟨ha.liveScope, ha.liveNodup, ha.holders.atHeader h rb⟩

omit [DecidableEq Ty] in
theorem scoped_join (c : Ctx Ty) {ps : List (AState Ty)} (h : ∀ a ∈ ps, Good allow a) :
    Scoped (joinLive c ps).1 := by
  cases ps with
  | nil => exact (empty_good (allow := allow)).liveScope
  | cons a ps =>
    simp only [joinLive]
    apply fold_inv (fun p : AState Ty × List OwnRejection => Scoped p.1) (h a (by simp)).liveScope
    rintro ⟨s, rs⟩ hs b hb x hm
    obtain ⟨hx, hy⟩ := List.mem_filter.mp hm
    have hy' := (h b (by simp [hb])).liveScope x (by simpa using hy)
    exact List.mem_filter.mpr ⟨hs x hx, by simpa using hy'⟩

theorem input_good (c : Ctx Ty) {ps : List (AState Ty)} (h : ∀ a ∈ ps, Good allow a)
    (hex : Holders allow xs) (params : ∀ x, allow (.refParam x)) : Good allow (passInput c ps xs).1 := by
  unfold passInput
  split
  · have he := entry_good c.body params
    exact ⟨he.liveScope, he.liveNodup, (((he.holders.atHeader _ _).entering _ _).enter hex _).keys _ _⟩
  · have hj : Holders allow (joinEdges (ps.map (·.holders))) := by
      apply holders_join
      intro ls hm
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact (h s hs).holders
    refine ⟨scoped_join c h, ?_, ?_⟩
    · cases ps with
      | nil => exact List.Pairwise.nil
      | cons a ps =>
        simp only [joinLive]
        apply fold_inv (fun p : AState Ty × List OwnRejection => p.1.live.Nodup)
          (h a (by simp)).liveNodup
        exact fun _ hn _ _ => List.Pairwise.sublist List.filter_sublist hn
    split
    · exact (((hj.atHeader _ _).entering _ _).enter hex _).keys _ _
    · exact hj

end Joins

namespace Joins

/-! ## Resolution in all passes, and the equation of the final pass -/

variable {allow : SRoot → Prop}
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool}
  {b : Body Ty} {po : PassOut Ty} {extra : Summaries Ty}

def BindingsFormed (allow : SRoot → Prop) (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) : Prop :=
  (∀ x, allow (.refParam x)) ∧ ∀ j, j < b.nodes.length → ∀ e ∈ ((b.nodes[j]?).getD {}).evs,
    e.referentFormed (ctxAt tc pr b j) = true ∧ FormationRoot allow e

theorem bindings_formed {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat}
    (hf : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    (params : ∀ x, allow (.refParam x))
    (roots : ∀ n ∈ b.nodes, ∀ e ∈ n.evs, FormationRoot allow e) :
    BindingsFormed allow tc (ask fn) b := by
  refine ⟨params, ?_⟩
  simp only [programFormed, Bool.and_eq_true] at hf
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hb
  have h := List.all_eq_true.mp hf.1.1.1.1 fn (List.mem_range.mpr hlt)
  simp only [hb, List.all_eq_true, List.mem_range] at h
  intro j hj
  have hn := h j hj
  let ex := (settle tc (ask fn) b (summaryFuel b) []).2.1
  have hp : (analyzeBody tc (ask fn) b).pass = runPass tc (ask fn) b ex :=
    settle_pass tc (ask fn) b (summaryFuel b) []
  simp only [hp, (recorded tc (ask fn) b ex hj).before, Option.bind_some, id,
    List.getElem?_eq_getElem hj, nodeFormed, Bool.and_eq_true] at hn
  rw [List.getElem?_eq_getElem hj]
  intro e he
  exact ⟨List.all_eq_true.mp hn.1.2 e he, roots _ (List.getElem_mem hj) e he⟩

def SummariesGood (allow : SRoot → Prop) (ex : Summaries Ty) := ∀ j, Holders allow (summaryAt ex j)

theorem pass_good (hf : BindingsFormed allow tc pr b) (hex : SummariesGood allow extra)
    (j : Nat) (hj : j < b.nodes.length) :
    let p := runPass tc pr b extra
    Good allow (input tc pr b extra p j).1 ∧ Good allow (output tc pr b extra p j).1 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    let p := runPass tc pr b extra
    have hi : Good allow (input tc pr b extra p j).1 := by
      apply input_good _ _ (hex j) hf.1
      intro a ha
      obtain ⟨i, hm, he⟩ := List.mem_filterMap.mp ha
      have lt := earlier hm
      have le := Nat.lt_trans lt hj
      rw [(recorded tc pr b extra le).after] at he
      have eq : (output tc pr b extra p i).1 = a := Option.some.inj he
      rw [← eq]
      exact (ih i lt le).2
    refine ⟨hi, ?_⟩
    unfold output passEvents
    apply fold_inv (init := ((input tc pr b extra p j).1, []))
      (fun z : AState Ty × List OwnRejection => Good allow z.1) hi
    intro z hz e he
    exact Good.event hz _ e (hf.2 j hj e he)

omit [DecidableEq Ty] in
theorem summary_map {j : Nat} {ns : List Nat} {f : Nat → List (Holder Ty)} (hj : j ∈ ns) :
    summaryAt (ns.map (fun n => (n, f n))) j = f j := by
  unfold summaryAt
  cases h : (ns.map (fun n => (n, f n))).find? (·.1 == j) with
  | none =>
    have hn := List.find?_eq_none.mp h (j, f j) (List.mem_map.mpr ⟨j, hj, rfl⟩)
    simp at hn
  | some pair =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have he : i = j := by simpa using List.find?_some h
    subst i
    rfl

omit [DecidableEq Ty] in
theorem head_lt {j : Nat} (hj : j ∈ heads b) : j < b.nodes.length :=
  List.mem_range.mp (List.mem_filter.mp hj).1

def backs (b : Body Ty) (po : PassOut Ty) (j : Nat) :=
  (backPreds b j).filterMap fun i => (po.outs[i]?).bind id

theorem next_at {j : Nat} {a : AState Ty} (hj : j ∈ heads b)
    (ha : po.ins[j]? = some (some a)) :
    summaryAt (nextSummaries b po extra) j =
      keepHolders (summaryAt extra j)
        (headerHolders (summaryAt extra j) a.holders j ((backs b po j).map (AState.atHeader j (reboundAt b j)))) := by
  unfold nextSummaries
  rw [summary_map hj]
  simp only [ha, Option.bind_some, id, Option.map_some, Option.getD_some, backs]

theorem next_good (hf : BindingsFormed allow tc pr b) (hex : SummariesGood allow extra) :
    SummariesGood allow (nextSummaries b (runPass tc pr b extra) extra) := by
  intro j
  by_cases hj : j ∈ heads b
  · have hj' := head_lt hj
    rw [next_at hj (recorded tc pr b extra hj').before]
    apply (hex j).keep
    apply (hex j).header (pass_good hf hex j hj').1.holders
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    apply Good.atHeader
    obtain ⟨i, hm, he⟩ := List.mem_filterMap.mp ha0
    have lt := List.mem_range.mp (List.mem_filter.mp hm).1
    rw [(recorded tc pr b extra lt).after] at he
    simp only [Option.bind_some, id, Option.some.injEq] at he
    subst a0
    exact (pass_good hf hex i lt).2
  · have hn : (nextSummaries b (runPass tc pr b extra) extra).find? (·.1 == j) = none := by
      apply List.find?_eq_none.mpr
      intro pair h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have : i ≠ j := fun e => hj (e ▸ hi)
      simp [this]
    unfold summaryAt
    rw [hn]
    exact no_holders

theorem settled (hf : BindingsFormed allow tc pr b) (fuel : Nat) (hex : SummariesGood allow extra)
    (hc : (settle tc pr b fuel extra).2.2 = true) :
    let r := settle tc pr b fuel extra
    SummariesGood allow r.2.1 ∧ nextSummaries b r.1 r.2.1 = r.2.1 := by
  induction fuel generalizing extra with
  | zero => simp [settle] at hc
  | succ n ih =>
    rw [settle] at hc ⊢
    split at hc
    · rename_i he
      rw [ite_eq_left he]
      exact ⟨hex, eq_of_beq he⟩
    · rename_i he
      rw [ite_eq_right he]
      exact ih (next_good hf hex) hc

structure FinalPass (allow : SRoot → Prop) (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty)
    (po : PassOut Ty) (extra : Summaries Ty) : Prop where
  run : po = runPass tc pr b extra
  fixed : nextSummaries b po extra = extra
  good : SummariesGood allow extra
  formed : BindingsFormed allow tc pr b
  clean : po.rejections = []
  loops : loopRejections tc pr b po = []

theorem nil_of_no_mem {α : Type} {xs : List α} (h : ∀ x ∈ xs, False) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x _ => exact (h x (by simp)).elim

theorem final_pass_for {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat}
    (hc : accepted tc ask prog = true) (hf : programFormed tc ask prog = true)
    (hb : prog[fn]? = some b) (params : ∀ x, allow (.refParam x))
    (roots : ∀ n ∈ b.nodes, ∀ e ∈ n.evs, FormationRoot allow e) :
    ∃ ex, FinalPass allow tc (ask fn) b (analyzeBody tc (ask fn) b).pass ex := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hb
  have hclean := body_not_rejected hc hb
  have hconv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 fn (List.mem_range.mpr lt)
  simp only [hb] at hconv
  have hform := bindings_formed hf hb params roots
  have he := settled hform (summaryFuel b) (extra := []) (fun _ => no_holders) hconv
  obtain ⟨hp, hl⟩ := List.append_eq_nil_iff.mp hclean
  exact ⟨_, settle_pass tc (ask fn) b (summaryFuel b) [], he.2, he.1, hform, hp, hl⟩

theorem final_pass {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat}
    (hc : accepted tc ask prog = true) (hf : programFormed tc ask prog = true)
    (hb : prog[fn]? = some b) :
    ∃ ex, FinalPass (fun _ => True) tc (ask fn) b (analyzeBody tc (ask fn) b).pass ex :=
  final_pass_for hc hf hb (fun _ => trivial) (by
    intro n _ e _
    cases e <;> exact True.intro)

theorem FinalPass.atNode (h : FinalPass allow tc pr b po extra) {j : Nat} (hj : j < b.nodes.length) :
    Recorded tc pr b extra po j := by rw [h.run]; exact recorded tc pr b extra hj

theorem FinalPass.goodAt (h : FinalPass allow tc pr b po extra) {j : Nat} (hj : j < b.nodes.length) :
    Good allow (input tc pr b extra po j).1 ∧ Good allow (output tc pr b extra po j).1 := by
  rw [h.run]
  exact pass_good h.formed h.good j hj

end Joins

namespace Joins

/-! ## Valid holders at the destination account for every incoming edge -/

variable {allow : SRoot → Prop}
variable {Ty : Type} {xs ys : List (Holder Ty)} {x y : Holder Ty}

/-- Read an invariant of the final accumulator backwards. Each step gives the
invariant of the previous accumulator and a fact about the element it read. -/
theorem fold_back {α β : Type} {f : β → α → β} {xs : List α} {init : β}
    (I : β → Prop) (J : α → Prop) (step : ∀ a b, I (f a b) → I a ∧ J b)
    (h : I (xs.foldl f init)) : I init ∧ ∀ b ∈ xs, J b := by
  induction xs generalizing init with
  | nil => exact ⟨h, by simp⟩
  | cons b bs ih =>
    obtain ⟨hab, ht⟩ := ih (init := f init b) h
    obtain ⟨ha, hb⟩ := step init b hab
    exact ⟨ha, fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hb) (ht z)⟩

/-- A witness crossing an edge into node `k` may be shortened only at
the destination holder's own identity. Selector paths have a separate
identity because a target and a set can be rebound independently. -/
def Retains (k : Nat) (y x : Holder Ty) : Prop :=
  (∀ {P}, StableAt (k, x.name) P → Has P y.targets → Has P x.targets) ∧
  (∀ {P}, StableAt (k, "$keys" ++ x.name) P → HasSet P y.dependencies → HasSet P x.dependencies)

def FromEdge (k : Nat) (xs : List (Holder Ty)) (x : Holder Ty) : Prop :=
  ∃ y ∈ xs, y.name = x.name ∧ y.invalid = none ∧ Retains k y x

def Carries (k : Nat) (xs ys : List (Holder Ty)) : Prop :=
  ∀ x ∈ ys, x.invalid = none → FromEdge k xs x

variable {k : Nat}

theorem unbound_invalid (x : Holder Ty) : (unboundOnEdge x).invalid ≠ none := by
  cases h : x.invalid <;> simp [unboundOnEdge, h]

theorem FromEdge.trans (h : FromEdge k xs y) (hn : y.name = x.name) (hr : Retains k y x) :
    FromEdge k xs x := by
  obtain ⟨g, hm, he, hv, ht⟩ := h
  refine ⟨g, hm, he.trans hn, hv, ?_⟩
  constructor
  · intro P hs hp
    exact hr.1 hs (ht.1 (by rw [hn]; exact hs) hp)
  · intro P hs hp
    exact hr.2 hs (ht.2 (by rw [hn]; exact hs) hp)

variable [DecidableEq Ty]

theorem from_join (h : FromEdge k (joinHolders xs ys) x) : FromEdge k xs x ∧ FromEdge k ys x := by
  obtain ⟨g, hm, hn, hv, ht⟩ := h
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    cases hf : ys.find? (·.name == a.name) with
    | none =>
      simp only [hf] at he
      subst g
      exact (unbound_invalid a hv).elim
    | some b =>
      simp only [hf] at he
      subst g
      have hb : b.name = a.name := by simpa using List.find?_some hf
      have hv' : a.invalid = none ∧ b.invalid = none := by
        cases hi : a.invalid <;> simp [mergeHolder, hi] at hv ⊢
        exact hv
      constructor
      · refine ⟨a, ha, hn, hv'.1, ?_⟩
        constructor
        · rintro P hs ⟨l, hl, hp⟩
          exact ht.1 hs ⟨l, List.mem_eraseDups.mpr (List.mem_append.mpr (.inl hl)), hp⟩
        · rintro P hs ⟨d, hd, hp⟩
          exact ht.2 hs ⟨d, List.mem_eraseDups.mpr (List.mem_append.mpr (.inl hd)), hp⟩
      · refine ⟨b, List.mem_of_find?_eq_some hf, hb.trans hn, hv'.2, ?_⟩
        constructor
        · rintro P hs ⟨l, hl, hp⟩
          exact ht.1 hs ⟨l, List.mem_eraseDups.mpr (List.mem_append.mpr (.inr hl)), hp⟩
        · rintro P hs ⟨d, hd, hp⟩
          exact ht.2 hs ⟨d, List.mem_eraseDups.mpr (List.mem_append.mpr (.inr hd)), hp⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact (unbound_invalid a hv).elim

theorem carries_join {es : List (List (Holder Ty))} (he : xs ∈ es) : Carries k xs (joinEdges es) := by
  intro g hm hv
  cases es with
  | nil => simp at he
  | cons seed rest =>
    have h : FromEdge k (rest.foldl joinHolders seed) g := ⟨g, hm, rfl, hv, ⟨fun _ h => h, fun _ h => h⟩⟩
    have hs := fold_back (FromEdge k · g) (FromEdge k · g) (fun _ _ => from_join) h
    exact (List.mem_cons.mp he).elim (fun e => e.symm ▸ hs.1) (hs.2 xs)

/-- A holder valid on entry to a header was valid on the entering edges, and
its summary is valid and names no local binding the header holds dead. -/
theorem from_entry {j : Nat} {live : List String} (hm : x ∈ enterHolders j live xs ys)
    (hv : x.invalid = none) :
    FromEdge j xs x ∧ ∀ g, ys.find? (·.name == x.name) = some g →
      g.invalid = none ∧ Retains j g x ∧ namesDeadLocal live g.targets = false := by
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hm
  cases hf : ys.find? (·.name == e.name) with
  | none =>
    simp only [hf] at eq
    subst x
    exact ⟨⟨e, he, rfl, hv, ⟨fun _ h => h, fun _ h => h⟩⟩, by simp [hf]⟩
  | some g =>
    simp only [hf] at eq
    subst x
    cases hi : e.invalid with
    | some w => simp [hi] at hv
    | none =>
      cases hg : g.invalid with
      | some w => simp [hi, hg] at hv
      | none =>
        have hd : namesDeadLocal live g.targets = false := by
          cases hn : namesDeadLocal live g.targets
          · rfl
          · simp [hi, hg, hn] at hv
        refine ⟨⟨e, he, rfl, hi, ⟨fun hs hp => fold_has _ hs _ _ (.inl hp),
          fun hs hp => fold_dep_has _ _ hs _ _ (.inl hp)⟩⟩, ?_⟩
        intro u hu
        change ys.find? (·.name == e.name) = some u at hu
        rw [hf] at hu
        cases Option.some.inj hu
        exact ⟨hg, ⟨fun hs hp => fold_has _ hs _ _ (.inr hp),
          fun hs hp => fold_dep_has _ _ hs _ _ (.inr hp)⟩, hd⟩

/-- Joining a variable's locations into one description for each root keeps each
witness of its locations that a contribution at the head keeps. -/
theorem joinEntering_has {P : Loc Ty → Prop} (h : Nat) (rb : List String) (x : Holder Ty)
    (hs : StableAt (h, x.name) P) (hp : Has P x.targets) : Has P (x.joinEntering h rb).targets := by
  unfold Holder.joinEntering
  split
  · exact fold_has _ hs _ _ (.inr hp)
  · exact hp

theorem from_entering {j : Nat} {rb : List String}
    (h : FromEdge j (xs.map (Holder.joinEntering j rb)) x) : FromEdge j xs x := by
  obtain ⟨_, hm, hn, hv, hr⟩ := h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinEntering_name] at hn
  rw [Holder.joinEntering_invalid] at hv
  refine ⟨y, hy, hn, hv, ?_, ?_⟩
  · intro P hs hp
    exact hr.1 hs (joinEntering_has j rb y (by rw [hn]; exact hs) hp)
  · intro P hs hp
    exact hr.2 hs (by rw [Holder.joinEntering_dependencies]; exact hp)

theorem retains_keys (j : Nat) (rb : List String) (y : Holder Ty) : Retains j y (y.joinKeySets j rb) := by
  constructor
  · intro P _ hp
    rw [Holder.joinKeySets_targets]
    exact hp
  · intro P hs hp
    rw [Holder.joinKeySets_name] at hs
    unfold Holder.joinKeySets
    split
    · exact joinSelectors_has hs hp
    · exact hp

/-- `from_entry` for the head's whole description, its key sets joined last
(`Holder.joinKeySets`). -/
theorem from_head {j : Nat} {live : List String} {rb : List String}
    (hm : x ∈ (enterHolders j live xs ys).map (Holder.joinKeySets j rb)) (hv : x.invalid = none) :
    FromEdge j xs x ∧ ∀ g, ys.find? (·.name == x.name) = some g →
      g.invalid = none ∧ Retains j g x ∧ namesDeadLocal live g.targets = false := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
  rw [Holder.joinKeySets_invalid] at hv
  obtain ⟨edge, back⟩ := from_entry hw hv
  have keep := retains_keys j rb w
  refine ⟨edge.trans (Holder.joinKeySets_name j rb w).symm keep, fun g hg => ?_⟩
  rw [Holder.joinKeySets_name] at hg
  obtain ⟨valid, had, dead⟩ := back g hg
  refine ⟨valid, ⟨fun hs hp => keep.1 hs (had.1 ?_ hp), fun hs hp => keep.2 hs (had.2 ?_ hp)⟩, dead⟩ <;>
    (rw [Holder.joinKeySets_name] at hs; exact hs)

theorem from_back {j : Nat} {s : AState Ty} (hv : x.invalid = none)
    (h : (addBack x j y s).invalid = none ∧ Retains j (addBack x j y s) x) :
    (y.invalid = none ∧ Retains j y x) ∧ FromEdge j s.holders x := by
  obtain ⟨hi, hr⟩ := h
  cases hy : y.invalid with
  | some w => simp [addBack, hy] at hi
  | none =>
    refine ⟨⟨rfl, ⟨fun hs hp => hr.1 hs (fold_has _ hs _ _ (.inl hp)),
      fun hs hp => hr.2 hs (fold_dep_has _ _ hs _ _ (.inl hp))⟩⟩, ?_⟩
    cases hf : s.holders.find? (·.name == x.name) with
    | none => simp [addBack, hy, hv, hf, unboundOnEdge] at hi
    | some b =>
      simp only [addBack, hy, hv, hf, Option.getD_some] at hi
      refine ⟨b, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hi, ?_⟩
      constructor
      · rintro P hs ⟨l, hl, hp⟩
        by_cases hm : l ∈ x.targets
        · exact ⟨l, hm, hp⟩
        · apply hr.1 hs
          unfold addBack
          simp only [hf, Option.getD_some]
          exact fold_has _ hs _ _ (.inr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hm]⟩, hp⟩)
      · rintro P hs ⟨d, hd, hp⟩
        by_cases hm : d ∈ x.dependencies
        · exact ⟨d, hm, hp⟩
        · apply hr.2 hs
          unfold addBack
          simp only [hf, Option.getD_some]
          exact fold_dep_has _ _ hs _ _ (.inr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hm]⟩, hp⟩)

/-- In the settled summary, looking up the name gives exactly the result
of folding the backedges. Its validity therefore holds on every backedge.
An omitted contribution is already a witness at the head. -/
theorem carries_back {j : Nat} {live rb : List String} {cur seed : List (Holder Ty)} {bs : List (AState Ty)}
    (hold : Holders allow xs) (hcur : Holders allow cur) (hb : ∀ s ∈ bs, Good allow s)
    (he : cur = (enterHolders j live seed xs).map (Holder.joinKeySets j rb))
    (hfix : keepHolders xs (headerHolders xs cur j bs) = xs)
    {s : AState Ty} (hm : s ∈ bs) : Carries j s.holders cur := by
  intro x hx hv
  let g := summarizeHolder xs j bs x
  have hg : g ∈ xs := by
    have hmem : g ∈ headerHolders xs cur j bs := List.mem_map.mpr ⟨x, hx, rfl⟩
    have hk := kept (xs := xs) (hold.header hcur j hb) hmem
    rw [hfix] at hk
    exact hk
  have hn : g.name = x.name := by
    unfold g summarizeHolder
    apply fold_inv (fun acc : Holder Ty => acc.name = x.name)
    · cases hf : xs.find? (·.name == x.name) with
      | none => rfl
      | some u => simpa using List.find?_some hf
    · exact fun _ h _ _ => h
  have hf := hold.lookup hg
  rw [hn] at hf
  rw [he] at hx
  have h := (from_head hx hv).2 g hf
  have h' : g.invalid = none ∧ Retains j g x := ⟨h.1, h.2.1⟩
  unfold g summarizeHolder at h'
  exact (fold_back (fun a : Holder Ty => a.invalid = none ∧ Retains j a x)
    (fun t : AState Ty => FromEdge j t.holders x) (fun _ _ => from_back hv) h').2 s hm

end Joins

namespace Joins

/-! ## The conversion at a loop head

A loop head converts what reaches it of each reference variable its loop may
rebind (`Holder.atHeader`) before the join, which is left as it is. The
conversion keeps a location's root and its static path shape, so it commutes
with the shortening a join makes (`StableAt`), and a converted location selects
what the location selects under a valuation that gives each identity the
value of the symbol at its position (`headerVal`). -/

variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem headerSteps_append (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss ts : List (StepR Ty)),
      headerSteps h g r pre (ss ++ ts) = headerSteps h g r pre ss ++ headerSteps h g r (pre ++ ss.map StepR.tag) ts
  | pre, [], ts => by simp [headerSteps]
  | pre, s :: ss, ts => by
    simp only [List.cons_append, headerSteps, List.map_cons, headerSteps_append h g r (pre ++ [s.tag]) ss ts,
      List.append_assoc, List.nil_append]

omit [DecidableEq Ty] in
private theorem headerSteps_lastPage (h : Nat) (g : String) (r : SRoot)
    (pre : List StepTag) (ss : List (StepR Ty)) :
    (headerSteps h g r pre ss).getLast?.any StepR.isPage = ss.getLast?.any StepR.isPage := by
  induction ss generalizing pre with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => cases s <;> rfl
    | cons t rest =>
      simp only [headerSteps, List.getLast?_cons_cons]
      exact ih (pre ++ [s.tag])

omit [DecidableEq Ty] in
theorem headerSteps_prefix {h : Nat} {g : String} {r : SRoot} {pre : List StepTag} {ss ts : List (StepR Ty)}
    (hp : ss <+: ts) : headerSteps h g r pre ss <+: headerSteps h g r pre ts := by
  obtain ⟨rest, rfl⟩ := hp
  rw [headerSteps_append]
  exact List.prefix_append _ _

omit [DecidableEq Ty] in
theorem headerSteps_measure (h : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR Ty)) :
    (headerSteps h g r pre ss).any StepR.isMeasure = ss.any StepR.isMeasure := by
  induction ss generalizing pre with
  | nil => rfl
  | cons x ss ih =>
    simp only [headerSteps, List.any_cons, ih]
    congr 1
    cases x <;> rfl

omit [DecidableEq Ty] in
/-- The conversion keeps whether a location crossed a measure. -/
theorem measured_atHeader (h : Nat) (g : String) (l : Loc Ty) :
    (l.atHeader h g).throughMeasure = l.throughMeasure := by
  cases l with
  | path p => exact headerSteps_measure h g p.root [] p.steps
  | cover a t suf crossed =>
    simp only [Loc.atHeader, Loc.crossed, Loc.throughMeasure, RPlace.atHeader, List.append_nil, List.any_append,
      headerSteps_measure]
    cases crossed.measure <;> cases a.steps.any StepR.isMeasure <;> cases suf.any StepR.isMeasure <;> rfl

omit [DecidableEq Ty] in
theorem headerSteps_content (h : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR Ty)) :
    (headerSteps h g r pre ss).any StepR.isContent = ss.any StepR.isContent := by
  induction ss generalizing pre with
  | nil => rfl
  | cons x ss ih =>
    simp only [headerSteps, List.any_cons, ih]
    congr 1
    cases x <;> rfl

omit [DecidableEq Ty] in
/-- The conversion keeps what a location crossed. -/
theorem crossed_atHeader (h : Nat) (g : String) (l : Loc Ty) : (l.atHeader h g).crossed = l.crossed := by
  have content : (l.atHeader h g).throughContent = l.throughContent := by
    cases l with
    | path p => exact headerSteps_content h g p.root [] p.steps
    | cover a t suf crossed =>
      simp only [Loc.atHeader, Loc.crossed, Loc.throughContent, RPlace.atHeader, List.append_nil, List.any_append,
        headerSteps_content]
      cases crossed.content <;> cases a.steps.any StepR.isContent <;> cases suf.any StepR.isContent <;> rfl
  unfold Loc.crossed
  rw [measured_atHeader, content]

omit [DecidableEq Ty] in
theorem mayWord_atHeader (h : Nat) (g : String) (b : Body Ty) (l : Loc Ty) :
    (l.atHeader h g).mayWord b = l.mayWord b := by
  unfold Loc.mayWord
  rw [measured_atHeader, known_atHeader]
  rfl

/-- The conversion keeps whether a holder may refer to a descriptor word. -/
theorem marks_atHeader (k : Nat) (rb : List String) (b : Body Ty) (x : Holder Ty) :
    (x.atHeader k rb).targets.any (Loc.mayWord b) = x.targets.any (Loc.mayWord b) := by
  unfold Holder.atHeader
  split
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
      exact ⟨l, hl, by rwa [mayWord_atHeader] at h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rwa [mayWord_atHeader]⟩
  · rfl

omit [DecidableEq Ty] in
/-- A cover of a location that may select a descriptor word may select one. -/
theorem stable_mayWord (b : Body Ty) {t : Nat × String} : StableAt t (fun l : Loc Ty => l.mayWord b = true) := by
  intro l p crossed hl hr _ hm
  unfold Loc.mayWord at hl ⊢
  rcases Bool.or_eq_true_iff.mp hl with through | root
  · exact Bool.or_eq_true_iff.mpr (.inl (by simp [Loc.throughMeasure, hm.measure through]))
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    show (match p.root with
      | .refParam y => !b.writesParam y
      | _ => false) = true
    rw [hr]
    exact root

omit [DecidableEq Ty] in
/-- A predicate that survives shortening survives it after the conversion. -/
theorem stable_atHeader {P : Loc Ty → Prop} {h : Nat} {g : String} (hs : StableAt (h, g) P) :
    StableAt (h, g) (fun l => P (l.atHeader h g)) := by
  intro l p _ hp hr hpre hm
  have hroot : (p.atHeader h g).root = (l.atHeader h g).known.root := by
    rw [known_atHeader]
    exact hr
  have hsteps : (p.atHeader h g).steps <+: (l.atHeader h g).known.steps := by
    rw [known_atHeader]
    show headerSteps h g p.root [] p.steps <+: headerSteps h g l.known.root [] l.known.steps
    rw [hr]
    exact headerSteps_prefix hpre
  exact hs hp hroot hsteps (by
    rw [crossed_atHeader]
    exact ⟨fun m => by simp [Loc.crossed, Loc.throughMeasure, hm.measure m],
      fun c => by simp [Loc.crossed, Loc.throughContent, hm.content c]⟩)

theorem has_atHeader {P : Loc Ty → Prop} {h : Nat} {g : String} {ls : List (Loc Ty)} :
    Has P ((ls.map (Loc.atHeader h g)).eraseDups) ↔ Has (fun l => P (l.atHeader h g)) ls := by
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hl)
    exact ⟨u, hu, hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨u.atHeader h g, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), hp⟩

theorem Holder.atHeader_nil (h : Nat) (x : Holder Ty) : x.atHeader h [] = x := by
  simp [Holder.atHeader]

theorem hasSet_atHeader {P : Loc Ty → Prop} {h : Nat} {rb : List String} {x : Holder Ty}
    (hm : rb.contains x.name = true) :
    HasSet P (x.atHeader h rb).dependencies ↔
      HasSet (fun l => P (l.atHeader h ("$keys" ++ x.name))) x.dependencies := by
  unfold Holder.atHeader
  rw [ite_eq_left hm]
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
    exact ⟨u, hu, hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), hp⟩

/-- What a holder retains of another of its name it retains of it after the
conversion. -/
theorem Retains.atHeader {h : Nat} {y x : Holder Ty} (hr : Retains h y x) (hn : y.name = x.name)
    (rb : List String) : Retains h (y.atHeader h rb) (x.atHeader h rb) := by
  by_cases hm : rb.contains x.name = true
  · have hmy : rb.contains y.name = true := by rw [hn]; exact hm
    constructor
    · intro P hs hp
      rw [Holder.atHeader_name] at hs
      have hy : (y.atHeader h rb).targets = (y.targets.map (Loc.atHeader h x.name)).eraseDups := by
        unfold Holder.atHeader
        rw [ite_eq_left hmy, hn]
      have hx : (x.atHeader h rb).targets = (x.targets.map (Loc.atHeader h x.name)).eraseDups := by
        unfold Holder.atHeader
        rw [ite_eq_left hm]
      rw [hy] at hp
      rw [hx]
      exact has_atHeader.mpr (hr.1 (stable_atHeader hs) (has_atHeader.mp hp))
    · intro P hs hp
      rw [Holder.atHeader_name] at hs
      rw [hasSet_atHeader hmy, hn] at hp
      rw [hasSet_atHeader hm]
      exact hr.2 (stable_atHeader hs) hp
  · have hmy : ¬ rb.contains y.name = true := by rw [hn]; exact hm
    simpa only [Holder.atHeader, ite_eq_right hmy, ite_eq_right hm] using hr

/-- The captured value step `s` holds at endpoint `e`: a subscript's, a
segment's or a page's index at 0, a range's ends at 0 and 1. -/
def symAt : StepR Ty → Nat → Option Sym
  | .key i, 0 | .keys i, 0 | .index _ i, 0 | .segment _ i, 0 | .page _ i, 0 => some i
  | .range _ lo _, 0 => some lo
  | .range _ _ hi, 1 => some hi
  | _, _ => none

/-- The valuation that gives each identity of loop head `h` and variable `g`
at place `p`'s root the value `v` gives the symbol `p` holds at the
identity's position and endpoint, and every other symbol its value under `v`.
-/
def headerVal (h : Nat) (g : String) (p : RPlace Ty) (v : Valuation) : Sym → Nat
  | .header h' g' r path e =>
    if h' = h ∧ g' = g ∧ r = p.root then
      match (p.steps[path.length - 1]?).bind (symAt · e) with
      | some i => v i
      | none => v (.header h' g' r path e)
    else v (.header h' g' r path e)
  | i => v i

/-- Valuation `w` gives each identity of `(h, g)` at root `r` that converted
steps `ss` name, after steps of kinds `pre`, the value `v` gives the symbol at
its position and endpoint. -/
def HeaderAgree (w v : Valuation) (h : Nat) (g : String) (r : SRoot) :
    List StepTag → List (StepR Ty) → Prop
  | _, [] => True
  | pre, s :: ss => (∀ e i, symAt s e = some i → w (.header h g r (pre ++ [s.tag]) e) = v i) ∧
      HeaderAgree w v h g r (pre ++ [s.tag]) ss

omit [DecidableEq Ty] in
theorem selStep_atHeader {tc : TypeCells Ty} {v w : Valuation} {st : Store} {h : Nat} {g : String}
    {r : SRoot} {pre : List StepTag} (sel : Sel) (s : StepR Ty)
    (hs : ∀ e i, symAt s e = some i → w (.header h g r (pre ++ [s.tag]) e) = v i) :
    selStep tc w st sel (s.atHeader h g r pre) = selStep tc v st sel s := by
  cases s with
  | deref => cases sel <;> rfl
  | field _ => cases sel <;> rfl
  | payload _ _ => cases sel <;> rfl
  | key i =>
    have hi : w (.header h g r (pre ++ [.key]) 0) = v i := hs 0 i rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hi]
  | keys i =>
    have hi : w (.header h g r (pre ++ [.keys]) 0) = v i := hs 0 i rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hi]
  | index t i =>
    have hi : w (.header h g r (pre ++ [.index]) 0) = v i := hs 0 i rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hi]
  | segment t i =>
    have hi : w (.header h g r (pre ++ [.segment]) 0) = v i := hs 0 i rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hi]
  | range t lo hi =>
    have hl : w (.header h g r (pre ++ [.range]) 0) = v lo := hs 0 lo rfl
    have hh : w (.header h g r (pre ++ [.range]) 1) = v hi := hs 1 hi rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hl, hh]
  | segAll _ => cases sel <;> rfl
  | page t k =>
    have hk : w (.header h g r (pre ++ [.page]) 0) = v k := hs 0 k rfl
    cases sel <;> simp only [StepR.atHeader, selStep, hk]
  | part _ _ | content => cases sel <;> rfl
  | measure _ => cases sel <;> rfl

omit [DecidableEq Ty] in
theorem foldl_atHeader {tc : TypeCells Ty} {v w : Valuation} {st : Store} {h : Nat} {g : String} {r : SRoot} :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)) (init : Option Sel), HeaderAgree w v h g r pre ss →
      (headerSteps h g r pre ss).foldl (fun acc s => acc.bind fun sel => selStep tc w st sel s) init =
        ss.foldl (fun acc s => acc.bind fun sel => selStep tc v st sel s) init
  | _, [], _, _ => rfl
  | pre, s :: ss, init, hag => by
    simp only [HeaderAgree] at hag
    simp only [headerSteps, List.foldl_cons]
    have hb : (init.bind fun sel => selStep tc w st sel (s.atHeader h g r pre)) =
        (init.bind fun sel => selStep tc v st sel s) := by
      cases init with
      | none => rfl
      | some sel => exact selStep_atHeader sel s hag.1
    rw [hb]
    exact foldl_atHeader (pre ++ [s.tag]) ss _ hag.2

omit [DecidableEq Ty] in
theorem concretize_atHeader {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} {h : Nat}
    {g : String} (p : RPlace Ty) (hag : HeaderAgree w v h g p.root [] p.steps) :
    concretize tc w st act (p.atHeader h g) = concretize tc v st act p := by
  unfold concretize
  exact foldl_atHeader [] p.steps _ hag

omit [DecidableEq Ty] in
theorem headerSteps_length (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)), (headerSteps h g r pre ss).length = ss.length
  | _, [] => rfl
  | pre, s :: ss => by simp only [headerSteps, List.length_cons, headerSteps_length h g r (pre ++ [s.tag]) ss]

omit [DecidableEq Ty] in
theorem headerSteps_take (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)) (n : Nat),
      (headerSteps h g r pre ss).take n = headerSteps h g r pre (ss.take n)
  | _, [], n => by simp [headerSteps]
  | pre, s :: ss, 0 => by simp [headerSteps]
  | pre, s :: ss, n + 1 => by
    simp only [headerSteps, List.take_succ_cons, headerSteps_take h g r (pre ++ [s.tag]) ss n]

omit [DecidableEq Ty] in
theorem headerSteps_getElem? (h : Nat) (g : String) (r : SRoot) :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)) (n : Nat),
      (headerSteps h g r pre ss)[n]? = (ss[n]?).map (fun s => s.atHeader h g r (pre ++ (ss.take n).map StepR.tag))
  | _, [], n => by simp [headerSteps]
  | pre, s :: ss, 0 => by simp [headerSteps]
  | pre, s :: ss, n + 1 => by
    simp only [headerSteps, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
      headerSteps_getElem? h g r (pre ++ [s.tag]) ss n, List.append_assoc, List.singleton_append]

omit [DecidableEq Ty] in
theorem HeaderAgree.take {w v : Valuation} {h : Nat} {g : String} {r : SRoot} :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)) (n : Nat),
      HeaderAgree w v h g r pre ss → HeaderAgree w v h g r pre (ss.take n)
  | _, [], _, _ => by simp [HeaderAgree]
  | _, _ :: _, 0, _ => by simp [HeaderAgree]
  | pre, s :: ss, n + 1, hag => by
    simp only [HeaderAgree] at hag
    rw [List.take_succ_cons]
    simp only [HeaderAgree]
    exact ⟨hag.1, HeaderAgree.take (pre ++ [s.tag]) ss n hag.2⟩

omit [DecidableEq Ty] in
theorem HeaderAgree.at {w v : Valuation} {h : Nat} {g : String} {r : SRoot} :
    ∀ (pre : List StepTag) (ss : List (StepR Ty)) (n : Nat) (s : StepR Ty),
      HeaderAgree w v h g r pre ss → ss[n]? = some s →
      ∀ e i, symAt s e = some i → w (.header h g r (pre ++ (ss.take n).map StepR.tag ++ [s.tag]) e) = v i
  | _, [], _, _, _, hs => by simp at hs
  | pre, x :: ss, 0, s, hag, hs => by
    simp only [HeaderAgree] at hag
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simpa using hag.1
  | pre, x :: ss, n + 1, s, hag, hs => by
    simp only [HeaderAgree] at hag
    simp only [List.getElem?_cons_succ] at hs
    have := HeaderAgree.at (pre ++ [x.tag]) ss n s hag.2 hs
    simpa using this

omit [DecidableEq Ty] in
theorem take_atHeader (h : Nat) (g : String) (p : RPlace Ty) (n : Nat) :
    (p.atHeader h g).take n = (p.take n).atHeader h g := by
  show RPlace.mk p.root ((headerSteps h g p.root [] p.steps).take n) =
    RPlace.mk p.root (headerSteps h g p.root [] (p.steps.take n))
  rw [headerSteps_take]

omit [DecidableEq Ty] in
theorem boundedIn_atHeader {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} {h : Nat}
    {g : String} (p : RPlace Ty) (hag : HeaderAgree w v h g p.root [] p.steps) :
    boundedIn (fun q => q.holds tc w st act) (p.atHeader h g) = boundedIn (fun q => q.holds tc v st act) p := by
  unfold boundedIn
  have hlen : (p.atHeader h g).steps.length = p.steps.length := headerSteps_length h g p.root [] p.steps
  rw [hlen]
  apply own_all_congr
  intro n _
  try dsimp only
  have hlenOf : lenOf tc w st act ((p.atHeader h g).take n) = lenOf tc v st act (p.take n) := by
    unfold lenOf
    rw [take_atHeader, concretize_atHeader (p.take n) (HeaderAgree.take [] p.steps n hag)]
  have hget : (p.atHeader h g).steps[n]? =
      (p.steps[n]?).map (fun s => s.atHeader h g p.root ([] ++ (p.steps.take n).map StepR.tag)) :=
    headerSteps_getElem? h g p.root [] p.steps n
  rw [hget]
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hat := HeaderAgree.at [] p.steps n s hag hs
    simp only [Option.map_some, List.nil_append] at hat ⊢
    cases s with
    | index t i =>
      have hi : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.index]) 0) = v i := hat 0 i rfl
      simp only [StepR.atHeader, Query.holds, hlenOf, hi]
    | range t lo hi =>
      have hh : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.range]) 1) = v hi := hat 1 hi rfl
      simp only [StepR.atHeader, Query.holds, hlenOf, hh]
    | deref => rfl
    | field _ => rfl
    | payload _ _ => rfl
    | segment t i =>
      have hi : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.segment]) 0) = v i := hat 0 i rfl
      simp only [StepR.atHeader, Query.holds, hlenOf, hi]
    | key _ | keys _ | segAll _ | content => rfl
    | page t i =>
      have hi : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.page]) 0) = v i := hat 0 i rfl
      simp only [StepR.atHeader, Query.holds, take_atHeader,
        concretize_atHeader (p.take n) (HeaderAgree.take [] p.steps n hag), hi]
    | part _ _ => rfl
    | measure _ => rfl

omit [DecidableEq Ty] in
theorem shapedAlong_atHeader {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} {h : Nat}
    {g : String} (p : RPlace Ty) (hag : HeaderAgree w v h g p.root [] p.steps) :
    shapedAlong tc w st act (p.atHeader h g) = shapedAlong tc v st act p := by
  unfold shapedAlong
  have hlen : (p.atHeader h g).steps.length = p.steps.length := headerSteps_length h g p.root [] p.steps
  rw [hlen]
  apply own_all_congr
  intro n _
  try dsimp only
  have hget : (p.atHeader h g).steps[n]? =
      (p.steps[n]?).map (fun s => s.atHeader h g p.root ([] ++ (p.steps.take n).map StepR.tag)) :=
    headerSteps_getElem? h g p.root [] p.steps n
  rw [hget]
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hat := HeaderAgree.at [] p.steps n s hag hs
    simp only [Option.map_some, List.nil_append] at hat ⊢
    have eq : concretize tc w st act ((p.atHeader h g).take n) = concretize tc v st act (p.take n) := by
      rw [take_atHeader, concretize_atHeader (p.take n) (HeaderAgree.take [] p.steps n hag)]
    simp only [eq]
    cases s with
    | segment t i =>
      have hi : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.segment]) 0) = v i := hat 0 i rfl
      simp only [StepR.atHeader, Sel.stepShaped, hi]
    | range t lo hi =>
      have hl : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.range]) 0) = v lo := hat 0 lo rfl
      have hh : w (.header h g p.root ((p.steps.take n).map StepR.tag ++ [.range]) 1) = v hi := hat 1 hi rfl
      simp only [StepR.atHeader, Sel.stepShaped, hl, hh]
    | _ => rfl

omit [DecidableEq Ty] in
theorem headerVal_agrees (h : Nat) (g : String) (p : RPlace Ty) (v : Valuation) :
    ∀ (n : Nat) (pre : List StepTag) (ss : List (StepR Ty)), pre.length = n → ss = p.steps.drop n →
      HeaderAgree (headerVal h g p v) v h g p.root pre ss
  | _, _, [], _, _ => by simp only [HeaderAgree]
  | n, pre, s :: ss, hl, hd => by
    simp only [HeaderAgree]
    have hn : p.steps[n]? = some s := by simpa using (congrArg List.head? hd).symm
    have ht : ss = p.steps.drop (n + 1) := by
      have := congrArg List.tail hd
      rw [List.tail_drop] at this
      exact this
    refine ⟨?_, headerVal_agrees h g p v (n + 1) (pre ++ [s.tag]) ss (by simp [hl]) ht⟩
    intro e i hi
    simp [headerVal, hl, hn, hi]

omit [DecidableEq Ty] in
/-- A location's conversion at a head selects what the location selects, its
identities valued as the location's symbols at their positions
(`headerVal`). -/
theorem locHolds_atHeader {tc : TypeCells Ty} {v : Valuation} {st : Store} {act : ActId} (h : Nat) (g : String)
    (l : Loc Ty) (ts : List Place) (base : Option RunBase) :
    locHolds tc (headerVal h g l.known v) st act (l.atHeader h g) ts base = locHolds tc v st act l ts base := by
  have hag := headerVal_agrees h g l.known v 0 [] l.known.steps rfl rfl
  have hb : (l.atHeader h g).boundedAt tc (headerVal h g l.known v) st act = l.boundedAt tc v st act := by
    unfold Loc.boundedAt
    rw [known_atHeader]
    rw [boundedIn_atHeader l.known hag, shapedAlong_atHeader l.known hag]
  have hs : locSelects tc (headerVal h g l.known v) st act (l.atHeader h g) ts base =
      locSelects tc v st act l ts base := by
    cases l with
    | path p =>
      have hc := concretize_atHeader (tc := tc) (st := st) (act := act) p hag
      have hp : (p.atHeader h g).steps.getLast?.any StepR.isPage = p.steps.getLast?.any StepR.isPage :=
        headerSteps_lastPage h g p.root [] p.steps
      simp only [Loc.atHeader, locSelects, hc]
      split
      · rename_i walk _
        cases walk <;> simp only [Sel.matchesCapture, hp]
      · rfl
    | cover a t s crossed =>
      have hc := concretize_atHeader (tc := tc) (st := st) (act := act) a hag
      have hf : concretizesB tc (headerVal h g (Loc.cover a t s crossed).known v) st act
          (.cover (a.atHeader h g) (h, g) [] (Loc.cover a t s crossed).crossed) =
            concretizesB tc v st act (.cover a t s crossed) := by
        funext q
        simp only [concretizesB, hc]
      simp only [Loc.atHeader, locSelects, hf, hc]
  unfold locHolds
  rw [hs, hb]

end Joins

namespace Joins

/-! ## Agreement on liveness in a common scope -/

variable {allow : SRoot → Prop}
variable {Ty : Type} {s t : AState Ty}

def LiveEq (s t : AState Ty) := ∀ x, x ∈ s.live ↔ x ∈ t.live

theorem live_of_clean (hs : Scoped s) (ht : Scoped t) (h : s.sameScope t = true)
    (hc : (s.scope.filter fun x => s.live.contains x != t.live.contains x) = []) : LiveEq s t := by
  intro x
  have sub := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  by_cases hx : x ∈ s.scope
  · have he : s.live.contains x = t.live.contains x := by
      apply Classical.byContradiction
      intro hne
      have hm : x ∈ s.scope.filter (fun z => s.live.contains z != t.live.contains z) :=
        List.mem_filter.mpr ⟨hx, bne_iff_ne.mpr hne⟩
      rw [hc] at hm
      exact List.not_mem_nil hm
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, he]
  · have hs' : x ∉ s.live := fun e => hx (hs x e)
    have ht' : x ∉ t.live := fun e => hx (by simpa using sub x (ht x e))
    simp [hs', ht']

/-- With no rejection the first comparison in a nonempty fold leaves
both the scope and the live list of the seed unchanged. -/
theorem join_cons (c : Ctx Ty) (rest : List (AState Ty)) (hs : Scoped s) (ht : Scoped t)
    (h : s.sameScope t = true) (hc : (joinLive c (s :: t :: rest)).2 = []) :
    LiveEq s t ∧ joinLive c (s :: t :: rest) = joinLive c (s :: rest) := by
  have scope : s.scope.filter t.scope.contains = s.scope :=
    List.filter_eq_self.mpr (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1)
  have clean : (s.scope.filter fun x => s.live.contains x != t.live.contains x) = [] := by
    apply Classical.byContradiction
    intro bad
    suffices (joinLive c (s :: t :: rest)).2 ≠ [] from this hc
    simp only [joinLive, List.foldl_cons]
    apply fold_inv (fun z : AState Ty × List OwnRejection => z.2 ≠ [])
    · intro he
      simp only [scope, List.nil_append] at he
      exact bad (List.map_eq_nil_iff.mp he)
    · rintro ⟨_, rs⟩ hn _ _ he
      exact hn (List.append_eq_nil_iff.mp he).1
  have agree := live_of_clean hs ht h clean
  have live : s.live.filter t.live.contains = s.live :=
    List.filter_eq_self.mpr (fun x hx => by simpa using (agree x).mp hx)
  exact ⟨agree, by simp only [joinLive, List.foldl_cons, scope, clean, live, List.map_nil, List.nil_append]⟩

def SameScopes (ps : List (AState Ty)) : Bool :=
  match ps with
  | s :: rest => rest.all s.sameScope
  | [] => true

theorem join_live (c : Ctx Ty) {ps : List (AState Ty)} (hg : ∀ a ∈ ps, Good allow a)
    (hs : SameScopes ps = true) (hc : (joinLive c ps).2 = []) :
    ∀ a ∈ ps, LiveEq a (joinLive c ps).1 := by
  cases ps with
  | nil => simp
  | cons seed rest =>
    induction rest with
    | nil =>
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact fun _ => Iff.rfl
    | cons b rest ih =>
      simp only [SameScopes, List.all_cons, Bool.and_eq_true] at hs
      have ht := join_cons c rest (hg seed (by simp)).liveScope (hg b (by simp)).liveScope hs.1 hc
      rw [ht.2] at hc ⊢
      have tail := ih (fun a ha => hg a (by
        simp only [List.mem_cons] at ha ⊢
        exact ha.elim Or.inl (fun h => .inr (.inr h)))) hs.2 hc
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact tail _ (by simp)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact fun x => (ht.1 x).symm.trans (tail _ (by simp) x)
      · exact tail _ (List.mem_cons_of_mem _ ha)

end Joins

namespace Joins

/-! ## Reading the two kinds of edge from the settled pass -/

variable {allow : SRoot → Prop}
variable {Ty : Type} {a o : AState Ty}

structure Transfer (k : Nat) (o a : AState Ty) : Prop where
  live : LiveEq o a
  refs : Carries k o.holders a.holders

def ClosedAt (b : Body Ty) (po : PassOut Ty) (k : Nat) (a : AState Ty) : Prop :=
  SameScopes (incoming b po k) = true ∧ ∀ o ∈ backs b po k, a.sameScope o = true

variable [DecidableEq Ty] {tc : TypeCells Ty} {pr : Nat → Query Ty → Bool}
  {b : Body Ty} {po : PassOut Ty} {extra : Summaries Ty} {j k : Nat}

/-- A call or self transfer starts with the parameters' bindings. Where
node zero is a loop head, its recorded input also reads the summary, which
retains the entering locations of each holder that remains valid. -/
theorem entry_transfer (hn : 0 < b.nodes.length)
    (ha : (analyzeBody tc pr b).pass.ins[0]? = some (some a)) :
    Transfer 0 ((entryState b).atHeader 0 (reboundAt b 0)) a := by
  change (settle tc pr b (summaryFuel b) []).1.ins[0]? = _ at ha
  rw [settle_pass, (recorded tc pr b _ hn).before] at ha
  rw [← Option.some.inj (Option.some.inj ha)]
  simp [input, passInput, ctxAt]
  refine ⟨fun _ => Iff.rfl, fun x hx hv => ?_⟩
  apply from_entering (rb := reboundAt b 0)
  simpa only [AState.atHeader, List.map_map] using (from_head hx hv).1

theorem closed_at {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat}
    (hf : programFormed tc ask prog = true) (hb : prog[fn]? = some b) (hk : k < b.nodes.length)
    (ha : (analyzeBody tc (ask fn) b).pass.ins[k]? = some (some a)) :
    ClosedAt b (analyzeBody tc (ask fn) b).pass k a := by
  simp only [programFormed, Bool.and_eq_true] at hf
  obtain ⟨hf', _⟩ := List.getElem?_eq_some_iff.mp hb
  have h := List.all_eq_true.mp hf.1.1.2 fn (List.mem_range.mpr hf')
  simp only [hb, List.all_eq_true, List.mem_range] at h
  have hn := h k hk
  simp only [ha, Option.bind_some, id, Bool.and_eq_true] at hn
  refine ⟨hn.1.1, ?_⟩
  intro s hs
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hs
  have eq := List.all_eq_true.mp hn.1.2 i hi
  simpa only [he, Option.map_some, Option.getD_some] using eq

theorem FinalPass.outGood (h : FinalPass allow tc pr b po extra) (hj : j < b.nodes.length)
    (ho : (po.outs[j]?).bind id = some o) : Good allow o := by
  rw [(h.atNode hj).after] at ho
  have he : (output tc pr b extra po j).1 = o := Option.some.inj ho
  exact he ▸ (h.goodAt hj).2

theorem FinalPass.forward (h : FinalPass allow tc pr b po extra) (hk : k < b.nodes.length)
    (hs : ClosedAt b po k a) (ha : po.ins[k]? = some (some a))
    (hj : j ∈ preds b k) (ho : (po.outs[j]?).bind id = some o) :
    Transfer k (o.atHeader k (reboundAt b k)) a := by
  have hm : o ∈ incoming b po k := List.mem_filterMap.mpr ⟨j, hj, ho⟩
  have hg : ∀ s ∈ incoming b po k, Good allow s := by
    intro s hmem
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hmem
    exact h.outGood (Nat.lt_trans (earlier hi) hk) he
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) (earlier hj))
  have hin := h.atNode hk
  have hc := hin.clean h.clean
  have eq := Option.some.inj (Option.some.inj (ha.symm.trans hin.before))
  have hjoined : Carries k o.holders (joinEdges ((incoming b po k).map (·.holders))) :=
    carries_join (List.mem_map.mpr ⟨o, hm, rfl⟩)
  rw [eq]
  simp [input, passInput, ctxAt, hk0] at hc ⊢
  refine ⟨join_live _ hg hs.1 hc o hm, ?_⟩
  intro x hx hv
  split at hx
  · have hfrom : FromEdge k ((joinEdges ((incoming b po k).map (·.holders))).map
        (Holder.atHeader k (reboundAt b k))) x := by
      apply from_entering (rb := reboundAt b k)
      simpa only [List.map_map] using (from_head hx hv).1
    obtain ⟨y', hy', hn, hvalid, hr⟩ := hfrom
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [Holder.atHeader_invalid] at hvalid
    rw [Holder.atHeader_name] at hn
    obtain ⟨z, hz, hzn, hzv, hzr⟩ := hjoined y hy hvalid
    refine ⟨z.atHeader k (reboundAt b k), List.mem_map.mpr ⟨z, hz, rfl⟩, ?_, ?_, ?_⟩
    · rw [Holder.atHeader_name]
      exact hzn.trans hn
    · rw [Holder.atHeader_invalid]
      exact hzv
    · have kept := hzr.atHeader hzn (reboundAt b k)
      constructor
      · intro P hs hp
        apply hr.1 hs
        refine kept.1 ?_ hp
        rw [Holder.atHeader_name, hn]
        exact hs
      · intro P hs hp
        apply hr.2 hs
        refine kept.2 ?_ hp
        rw [Holder.atHeader_name, hn]
        exact hs
  · rename_i hh
    have hrb : reboundAt b k = [] := by
      unfold reboundAt
      rw [ite_eq_right (by simpa using hh)]
    obtain ⟨z, hz, hzn, hzv, hzr⟩ := hjoined x hx hv
    refine ⟨z, ?_, hzn, hzv, hzr⟩
    rw [hrb]
    exact List.mem_map.mpr ⟨z, hz, Holder.atHeader_nil k z⟩

theorem FinalPass.back (h : FinalPass allow tc pr b po extra) (hk : k < b.nodes.length)
    (hs : ClosedAt b po k a) (ha : po.ins[k]? = some (some a))
    {node : Node Ty} (hn : b.nodes[j]? = some node) (hb : node.back = some k)
    (ho : (po.outs[j]?).bind id = some o) : Transfer k (o.atHeader k (reboundAt b k)) a := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have hj' : j ∈ backPreds b k :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, by rw [hn]; simp [hb]⟩
  have hm : o ∈ backs b po k := List.mem_filterMap.mpr ⟨j, hj', ho⟩
  have hh : k ∈ heads b := by
    have ne : backPreds b k ≠ [] := fun e => by simp [e] at hj'
    simp [heads, hk, ne]
  have hg : ∀ s ∈ backs b po k, Good allow s := by
    intro s hmem
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hmem
    exact h.outGood (List.mem_range.mp (List.mem_filter.mp hi).1) he
  have eq := Option.some.inj (Option.some.inj (ha.symm.trans (h.atNode hk).before))
  have ga : Good allow a := eq.symm ▸ (h.goodAt hk).1
  constructor
  · have clean : loopAgreement { tc, pr, body := b, node := k } a o = [] := by
      apply nil_of_no_mem
      intro r hr
      have he : r ∈ loopRejections tc pr b po :=
        List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
          simpa only [hn, Option.bind_some, hb, ha, id, ho] using hr⟩
      simp [h.loops] at he
    have hl := live_of_clean ga.liveScope (hg o hm).liveScope (hs.2 o hm) (List.map_eq_nil_iff.mp clean)
    exact fun x => (hl x).symm
  · have fix := next_at (extra := extra) hh ha
    rw [h.fixed] at fix
    have ent : ∃ live seed, a.holders =
        (enterHolders k live seed (summaryAt extra k)).map (Holder.joinKeySets k (reboundAt b k)) := by
      rw [eq]
      by_cases he : k = 0
      · refine ⟨(entryState b).live, ((entryState b).holders.map (Holder.atHeader k (reboundAt b k))).map
          (Holder.joinEntering k (reboundAt b k)), ?_⟩
        simp [input, passInput, ctxAt, he]
      · refine ⟨(joinLive (ctxAt tc pr b k) (incoming b po k)).1.live,
          ((joinEdges ((incoming b po k).map (·.holders))).map (Holder.atHeader k (reboundAt b k))).map
            (Holder.joinEntering k (reboundAt b k)), ?_⟩
        simp [input, passInput, ctxAt, he, hh]
    obtain ⟨_, seed, he⟩ := ent
    have hg' : ∀ s ∈ (backs b po k).map (AState.atHeader k (reboundAt b k)), Good allow s := by
      intro s hs'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs'
      exact (hg t ht).atHeader k _
    exact carries_back (h.good k) ga.holders hg' he fix.symm (List.mem_map.mpr ⟨o, hm, rfl⟩)

/-- What enters a head and what its backedges added are joined by one rule, so
the head holds one description of each root [REF-1, PRE-1]. -/
theorem headerOneDescription : HeaderOneDescription := by
  intro Ty _ c ps summary x hx hr
  have key : ∀ {live : List String} {seed : List (Holder Ty)},
      x ∈ (enterHolders c.node live (seed.map (Holder.joinEntering c.node (reboundAt c.body c.node))) summary).map
        (Holder.joinKeySets c.node (reboundAt c.body c.node)) →
      (x.targets.map Loc.root).Nodup ∧
        ∀ d ∈ x.dependencies, ∀ e ∈ x.dependencies, d.selector.root = e.selector.root → d.selector = e.selector := by
    intro live seed hm
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp hm
    have hc : (reboundAt c.body c.node).contains w.name = true := by
      rw [← eq, Holder.joinKeySets_name] at hr
      exact List.contains_iff_mem.mpr hr
    rw [← eq]
    constructor
    · rw [Holder.joinKeySets_targets]
      obtain ⟨e, he, eqw⟩ := List.mem_map.mp hw
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
      have hn : w.name = s.name := by
        rw [← eqw]
        split <;> exact Holder.joinEntering_name _ _ _
      have seeded : ((s.joinEntering c.node (reboundAt c.body c.node)).targets.map Loc.root).Nodup := by
        rw [hn] at hc
        unfold Holder.joinEntering
        rw [ite_eq_left hc]
        exact fold_one _ _ (by simp)
      rw [← eqw]
      split
      · exact fold_one _ _ seeded
      · exact seeded
    · unfold Holder.joinKeySets
      rw [ite_eq_left hc]
      intro d hd e he same
      exact one_of_root (fold_one _ _ (by simp)) (joinSelectors_mem hd).1 (joinSelectors_mem he).1 same
  unfold passInput at hx
  split at hx
  · exact key hx
  · dsimp only at hx
    split at hx
    · exact key hx
    · rename_i hh
      unfold reboundAt at hr
      rw [ite_eq_right hh] at hr
      cases hr

theorem edge_transfer {prog : OwnProgram Ty} {ask : Nat → Nat → Query Ty → Bool} {fn : Nat}
    (h : FinalPass allow tc (ask fn) b (analyzeBody tc (ask fn) b).pass extra)
    (hf : programFormed tc ask prog = true) (hb : prog[fn]? = some b)
    {node : Node Ty} (hn : b.nodes[j]? = some node) (he : k ∈ node.succ ∨ node.back = some k)
    (ho : ((analyzeBody tc (ask fn) b).pass.outs[j]?).bind id = some o)
    (ha : (analyzeBody tc (ask fn) b).pass.ins[k]? = some (some a)) :
    Transfer k (o.atHeader k (reboundAt b k)) a := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have hedges : b.edgesFormed = true := by
    simp only [programFormed, Bool.and_eq_true] at hf
    exact List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)
  have hs := List.all_eq_true.mp hedges j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at hs
  rcases he with hsuc | hback
  · have hl := List.all_eq_true.mp hs.1 k hsuc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact h.forward hl.2 (closed_at hf hb hl.2 ha) ha (by simp [preds, hl.1, hn, hsuc]) ho
  · have hl : k ≤ j := by simpa [hback] using hs.2
    have hk := Nat.lt_of_le_of_lt hl hj
    exact h.back hk (closed_at hf hb hk ha) ha hn hback ho

end Joins

namespace Joins

/-! ## Transport of the frame's store and trace facts -/

variable {allow : SRoot → Prop}
variable {Ty : Type} {a o : AState Ty} {tc : TypeCells Ty} {store : Store} {b : Body Ty}
  {act : ActId} {holes releasing : List Place} {rootTy : Root → Option Ty}

variable {k : Nat}

theorem Transfer.fit [DecidableEq Ty] (h : Transfer k o a) (hf : fitsIn tc store b act holes o = true) :
    fitsIn tc store b act holes a = true := by
  simp only [fitsIn, liveFit, Bool.and_eq_true] at hf ⊢
  exact ⟨⟨List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp hf.1.1 x ((h.live x).mpr hx)),
    hf.1.2⟩, hf.2⟩

theorem Transfer.owners (h : Transfer k o a) (ho : ownersLive store b act holes releasing o = true) :
    ownersLive store b act holes releasing a = true := by
  have eq : ∀ x, o.live.contains x = a.live.contains x := by
    intro x
    have he : o.live.contains x = true ↔ a.live.contains x = true := by simpa using h.live x
    cases ho' : o.live.contains x <;> cases ha' : a.live.contains x <;>
      rw [ho', ha'] at he <;> simp at he ⊢
  simpa only [ownersLive, eq] using ho

theorem Transfer.typed [DecidableEq Ty] (h : Transfer k o a) (ht : refsTyped tc store rootTy b act o = true) :
    refsTyped tc store rootTy b act a = true := by
  simp only [refsTyped, Bool.and_eq_true] at ht ⊢
  refine ⟨ht.1, List.all_eq_true.mpr ?_⟩
  intro x hx
  cases hv : x.invalid with
  | some _ => simp
  | none =>
    obtain ⟨y, hy, hn, hi, kept⟩ := h.refs x hx hv
    have typed := List.all_eq_true.mp ht.2 y hy
    simp only [hi, Option.isSome_none, Bool.false_or] at typed ⊢
    refine holderTyped_moved hn (fun mark => ?_) typed
    obtain ⟨l, hl, marked⟩ := List.any_eq_true.mp mark
    obtain ⟨z, hz, marked⟩ := kept.1 (stable_mayWord b) ⟨l, hl, marked⟩
    exact List.any_eq_true.mpr ⟨z, hz, marked⟩

theorem fitsIn_atHeader [DecidableEq Ty] (k : Nat) (rb : List String) :
    fitsIn tc store b act holes (o.atHeader k rb) = fitsIn tc store b act holes o := rfl

theorem ownersLive_atHeader [DecidableEq Ty] (k : Nat) (rb : List String) :
    ownersLive store b act holes releasing (o.atHeader k rb) = ownersLive store b act holes releasing o := rfl

theorem refsTyped_atHeader [DecidableEq Ty] (k : Nat) (rb : List String) :
    refsTyped tc store rootTy b act (o.atHeader k rb) = refsTyped tc store rootTy b act o := by
  simp only [refsTyped, AState.atHeader, List.all_map]
  congr 1
  apply own_all_congr
  intro x _
  simp only [Function.comp_apply, Holder.atHeader_invalid, holderTyped, Holder.atHeader_name,
    marks_atHeader]

/-- Across an edge, agreement with the state the edge leaves under one
valuation is agreement with the state it reaches under the valuation the step
carries it to (`CapturesCarried`). A variable the head may rebind holds the
edge's locations converted (`Holder.atHeader`), each of which selects what
the location selects under the valuation that gives the head's identities
the location's values (`locHolds_atHeader`), so some valuation makes the
variable's description select what it holds; any other variable's locations
keep their symbols, whose values the step keeps. -/
theorem Transfer.agrees [DecidableEq Ty] {val val' : Valuation} {trace : History}
    {rb : List String} (h : Transfer k (o.atHeader k rb) a) (hg : Good allow o)
    (hc : CapturesCarried tc rb a val val' store act)
    (hf : frameAgrees tc val store trace rootTy b act holes releasing o = true) :
    frameAgrees tc val' store trace rootTy b act holes releasing a = true := by
  simp only [frameAgrees, Bool.and_eq_true] at hf ⊢
  obtain ⟨⟨⟨hfit, hown⟩, ⟨⟨hrows, htyped⟩, hheld⟩⟩, href⟩ := hf
  rw [← fitsIn_atHeader k rb] at hfit
  rw [← ownersLive_atHeader k rb] at hown
  rw [← refsTyped_atHeader k rb] at htyped
  refine ⟨⟨⟨h.fit hfit, h.owners hown⟩, ⟨⟨hrows, h.typed htyped⟩, hheld⟩⟩, List.all_eq_true.mpr ?_⟩
  intro x hx
  cases hv : x.invalid with
  | some _ => simp
  | none =>
    obtain ⟨y', hy', hn, hi, ht⟩ := h.refs x hx hv
    have hy'' : y' ∈ o.holders.map (Holder.atHeader k rb) := hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy''
    rw [Holder.atHeader_name] at hn
    rw [Holder.atHeader_invalid] at hi
    obtain ⟨hreb, hkeep⟩ := hc x hx hv
    have hr := List.all_eq_true.mp href y hy
    simp only [hi, hn, Option.isSome_none, Bool.false_or] at hr ⊢
    cases he : store.root? (.binding act x.name) with
    | none => simp [he] at hr
    | some held =>
      cases hs : held.targets with
      | none => simp [he, hs] at hr
      | some ts =>
        simp only [he, hs, Bool.and_eq_true] at hr ⊢
        obtain ⟨⟨⟨hw, hexists⟩, hvalid⟩, hfits⟩ := hr
        refine ⟨⟨⟨?_, hexists⟩, hvalid⟩, hfits⟩
        obtain ⟨l, hl, hp⟩ := List.any_eq_true.mp hw
        by_cases hm : x.name ∈ rb
        · have hmy : rb.contains y.name = true := by rw [hn]; exact List.contains_iff_mem.mpr hm
          have hyt : (y.atHeader k rb).targets = (y.targets.map (Loc.atHeader k y.name)).eraseDups := by
            unfold Holder.atHeader
            rw [ite_eq_left hmy]
          have hp' := locHolds_atHeader (tc := tc) (v := val) (st := store) (act := act) k y.name l ts held.base
          rw [hp] at hp'
          obtain ⟨u, hu, _, hu'⟩ := ht.1
            (stable_holds tc (headerVal k y.name l.known val) store act ts held.base (t := (k, x.name)))
            ⟨l.atHeader k y.name, by rw [hyt]; exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
              resolved_atHeader (hg.holders.paths y hy l hl).1, hp'⟩
          have hsel : holderSelected tc val' store act x = true :=
            hreb hm ⟨headerVal k y.name l.known val, by
              simp only [holderSelected, he, hs]
              exact List.any_eq_true.mpr ⟨u, hu, hu'⟩⟩
          simpa only [holderSelected, he, hs] using hsel
        · have hmy : ¬ rb.contains y.name = true := fun e => hm (hn ▸ List.contains_iff_mem.mp e)
          have hyt : y.atHeader k rb = y := by
            unfold Holder.atHeader
            rw [ite_eq_right hmy]
          rw [hyt] at ht
          obtain ⟨u, hu, _, hu'⟩ := ht.1 (stable_holds tc val store act ts held.base (t := (k, x.name)))
            ⟨l, hl, (hg.holders.paths y hy l hl).1, hp⟩
          have heq : locHolds tc val' store act u ts held.base = locHolds tc val store act u ts held.base := by
            apply locHolds_congr
            intro i hi'
            exact (hkeep hm).1 u hu i (Loc.mem_syms_of_known hi')
          exact List.any_eq_true.mpr ⟨u, hu, by simp only [heq]; exact hu'⟩

end Joins

/-- For any incoming edge, each concrete key set selected on that edge
still has a witness in the valid destination holder. Rebinding at a
loop header gives captured indices fresh symbols. -/
def EdgeKeepsSelectors : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (fn j k : Nat) (b : Body Ty)
    (node : Node Ty) (o a : AState Ty) (x : Holder Ty),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → (k ∈ node.succ ∨ node.back = some k) → R.outAt fn j = some o →
    R.stateAt fn k = some a → x ∈ a.holders → x.invalid = none →
    ∃ y ∈ o.holders, y.name = x.name ∧ y.invalid = none ∧
      ∀ (store : Store) (act : ActId) (q : Place) (v : Valuation) (d : SelectionDep Ty),
        d ∈ y.dependencies → Joins.Resolved d.selector →
        locHolds R.tc v store act d.selector [q] none = true →
        ∃ v', Joins.HasSet (fun l => Joins.Resolved l ∧ locHolds R.tc v' store act l [q] none = true)
          x.dependencies

theorem edgeKeepsSelectors : EdgeKeepsSelectors := by
  intro C P Ty code dec R fn j k b node o a x hc hf hb hn he ho ha hx hv
  obtain ⟨ex, hp⟩ := Joins.final_pass hc hf hb
  simp only [Realized.outAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ho
  have tr := Joins.edge_transfer hp hf hb hn he ho (Realized.ins_of_stateAt hb ha)
  obtain ⟨y', hy', name, valid, kept⟩ := tr.refs x hx hv
  let rb := reboundAt b k
  have mem : y' ∈ o.holders.map (Holder.atHeader k rb) := hy'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  rw [Holder.atHeader_name] at name
  rw [Holder.atHeader_invalid] at valid
  refine ⟨y, hy, name, valid, ?_⟩
  intro store act q v d hd hr sel
  by_cases hm : rb.contains y.name = true
  · let g := "$keys" ++ y.name
    let v' := Joins.headerVal k g d.selector.known v
    refine ⟨v', kept.2 (Joins.stable_holds R.tc v' store act [q] none) ?_⟩
    rw [Joins.hasSet_atHeader hm]
    exact ⟨d, hd, Joins.resolved_atHeader hr, (Joins.locHolds_atHeader k g d.selector [q] none).trans sel⟩
  · have eq : y.atHeader k rb = y := by
      unfold Holder.atHeader
      rw [ite_eq_right hm]
    rw [eq] at kept
    exact ⟨v, kept.2 (Joins.stable_holds R.tc v store act [q] none) ⟨d, hd, hr, sel⟩⟩

theorem edgeKeepsAgreement : EdgeKeepsAgreement := by
  intro C P Ty code dec R fn j k b node o a val val' store trace rootTy act holes releasing
    hc hf hb hn he ho ha hcarry hagree
  obtain ⟨ex, hp⟩ := Joins.final_pass hc hf hb
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  simp only [Realized.outAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ho
  have tr := Joins.edge_transfer hp hf hb hn he ho (Realized.ins_of_stateAt hb ha)
  exact tr.agrees (hp.outGood hj ho) hcarry hagree

end Kernel
