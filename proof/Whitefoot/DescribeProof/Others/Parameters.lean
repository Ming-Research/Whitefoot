module

public import Whitefoot.CallProof.Standing
public import Whitefoot.DescribeProof.EntryRows
public import Whitefoot.DescribeProof.Others.Holds
public import Whitefoot.OwnProofs.CutRow
public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.StartStore
public import Whitefoot.OwnProofs.TailSteps

/-!
# Where a reference parameter pointed as its activation began (part L8, #2021)

An activation's record keeps the store it began in, and a root that stands for a
reference parameter's referent is placed where the parameter pointed there. In
each running execution, for each frame of each strand, that place is one the
activation reaches and no binding of the activation, and it holds no reference
(`given`): it is in the state of an object the strand holds while an atomic
statement is open in a frame below, in a binding that a frame below declares as a
value or that the entry's caller lent, or in a constant (`Pointed`). The call that
began the activation passed the reference, and the reference selects what the
parameter may receive (`rowCallArguments`), from the statement open in the caller or
from a parameter of the caller (`row_leaves`); the entry's references are those of
the start [PROG-3] (`start_pointed`). A frame below stays where it is, so its
statement stays open and the strand holds the object until the activation has ended.

The facts are of the activation a frame runs, not of the one it is read in. The
proof covers no member of an overlap site and nothing a member calls: the facts of
chapter 7 it takes (`ExitHistory.frame_ids`, `ExitFacts.accessible`,
`StateHeld.row_leaves`, the stack of atomic statements) are stated of executions
that began no member. #2253 restates them; a call gives a member's callee its
references as it gives any other activation.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Parameters

open CallProof Home Others

/-! ## The frames a step leaves -/

section Frames

variable {P : Type}

/-- Each frame of `gs`, with the frames below it, is one of `fs` but for the
frame's own point and children. -/
def Kept (fs gs : List (Frame P)) : Prop :=
  ∀ g rest, (g :: rest) <:+ gs → ∃ k, (k :: rest) <:+ fs ∧ k.act = g.act

theorem Kept.refl (fs : List (Frame P)) : Kept fs fs := fun g _ sub => ⟨g, sub, rfl⟩

theorem Kept.head {f f' : Frame P} {fs : List (Frame P)} (same : f'.act = f.act) : Kept (f :: fs) (f' :: fs) := by
  intro g rest sub
  rcases List.suffix_cons_iff.1 sub with eq | below
  · cases eq
    exact ⟨f, List.suffix_refl _, same.symm⟩
  · exact ⟨g, below.trans (List.suffix_cons _ _), rfl⟩

theorem Kept.below (f : Frame P) (fs : List (Frame P)) : Kept (f :: fs) fs :=
  fun g _ sub => ⟨g, sub.trans (List.suffix_cons _ _), rfl⟩

theorem Kept.none_ (fs : List (Frame P)) : Kept fs [] := fun _ _ sub => by
  have := sub.length_le
  simp at this

/-- A move that begins no activation keeps the frames. -/
theorem move_kept {C : Type} [Code C P] {c : C} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
    (move : Move c new fs md gs md') (none_ : ∀ a, ¬ new a) : Kept fs gs := by
  cases move with
  | still => exact .refl _
  | leave => exact .head rfl
  | leaveNone => exact .refl _
  | next => exact .head rfl
  | enter => exact .head rfl
  | call _ opened => exact absurd opened (none_ _)
  | @inOrder f fs members cells n gs _ all =>
    cases gs with
    | nil => exact .head rfl
    | cons g gs => exact absurd (all g List.mem_cons_self).2.2.1 (none_ _)
  | ret => exact .below _ _
  | tail _ opened => exact absurd opened (none_ _)

/-- What a row's control leaves of its strand, or the strand it begins. -/
inductive After (m : Machine P) (st : Strand P) (f : Frame P) (fs : List (Frame P)) (ctl : Control P)
    (y : Strand P) : Prop where
  | kept : Kept st.frames y.frames → After m st f fs ctl y
  | tail {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} :
      ctl = .tail entry args rel →
      y = { st with
        frames := { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests,
                    origin := f.origin } :: fs
        pending := st.pending ++ (rel.map fun x => (st.reached x.1, x.2)).map
          (fun x => Pending.release x.1 x.2) ++ [Pending.drop f.act] } → After m st f fs ctl y
  | call {entry q : P} {args : List (String × Held)} {dests : List Place} : ctl = .call entry args dests q →
      y = { st with frames := { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } ::
        { f with point := q } :: fs } → After m st f fs ctl y
  | start {entry q : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)} :
      ctl = .start entry args dest q walk →
      y = { id := f.origin ++ [(m.counts f.origin).started]
            frames := [{ point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0)
                         origin := f.origin ++ [(m.counts f.origin).started] }]
            resultTo := dest, resultRelease := walk } → After m st f fs ctl y

theorem row_after {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff es : List Effect} (frames : st.frames = f :: fs)
    (plain : (ctl.realizable || ctl.concurrent) = true)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    ∀ y ∈ n.strands, y ∈ m.strands ∨ After m st f fs ctl y := by
  have one : ∀ {X : Strand P}, n.strands = Strands.setL m.strands X → After m st f fs ctl X →
      ∀ y ∈ n.strands, y ∈ m.strands ∨ After m st f fs ctl y := by
    intro X e h y hy
    rw [e] at hy
    rcases out_set hy with rfl | old
    · exact .inr h
    · exact .inl old
  have goes : ∀ {X : Strand P} {k : Frame P}, X.frames = k :: fs → k.act = f.act → After m st f fs ctl X := by
    intro X k hf same
    refine .kept ?_
    rw [frames, hf]
    exact .head same
  cases ctl with
  | goto q => exact one (Strands.goto_strands ok) (goes rfl rfl)
  | tail entry args rel => exact one (Strands.tail_strands ok) (.tail rfl rfl)
  | call entry args dests resume => exact one (Strands.call_strands ok) (.call rfl rfl)
  | ret results =>
    rcases Strands.ret_strands ok with same | ⟨rfl, _, _, e⟩ | ⟨rfl, _, _, e⟩ | ⟨g, rest, rfl, e⟩
    · intro y hy
      rw [same] at hy
      exact .inl hy
    · exact one e (.kept (Kept.none_ _))
    · exact one e (.kept (Kept.none_ _))
    · refine one e (.kept ?_)
      rw [frames]
      exact .below _ _
  | start entry args dest q walk =>
    simp only [applyControl] at ok
    cases ok
    intro y hy
    rcases CleanupReached.mem_set hy with rfl | ⟨old, _⟩
    · exact .inr (goes rfl rfl)
    · rw [Machine.emit_strands, Strands.setCounts_strands] at old
      rcases List.mem_append.mp old with old | new
      · exact .inl old
      · exact .inr (.start rfl (List.mem_singleton.mp new))
  | join q => exact one (Strands.join_strands ok) (goes rfl rfl)
  | joinOne dest q =>
    obtain ⟨_, _, _, _, _, e⟩ := Strands.joinOne_strands ok
    exact one e (goes rfl rfl)
  | create kind walk value dest q => exact one (Strands.ctlCreate_strands ok) (goes rfl rfl)
  | share o dest q => exact one (Strands.ctlShare_strands ok) (goes rfl rfl)
  | close handle dest q =>
    obtain ⟨_, _, _, _, e⟩ := Strands.ctlClose_strands ok
    exact one e (goes rfl rfl)
  | scopeExit ends rel q =>
    obtain ⟨_, e⟩ := Strands.scopeExit_strands ok
    exact one e (goes rfl rfl)
  | atomicBegin target header q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicBegin_strands ok
    exact one e (goes frames rfl)
  | atomicEnd q =>
    obtain ⟨_, e⟩ := Strands.ctlAtomicEnd_strands ok
    exact one e (goes rfl rfl)
  | host fn args waits dest writes q =>
    obtain ⟨_, e, _⟩ := Strands.ctlHost_strands ok
    exact one e (goes rfl rfl)
  | input dest q => exact one (Strands.ctlInput_strands ok) (goes rfl rfl)
  | endExecution fn args status dest =>
    intro y hy
    rw [Strands.ctlEnd_strands ok] at hy
    exact .inl hy
  | _ => simp [Control.realizable, Control.concurrent] at plain

end Frames

/-! ## What a call passes -/

section Rows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {fs : List (Frame P)} {u : Store} {evs : List RowEvent} {ctl : Control P}

/-- What a row of a realized run passes lies outside the activation it begins. -/
theorem row_passes (reach : R.run.Reached m) (run : R.run.Running m s st f)
    (res : R.result m st f = .ok u evs ctl) :
    StackOrder.Passed m.counts f.origin ctl ∧ (ctl.realizable || ctl.concurrent) = true := by
  rcases running_cases reach.1 run with ⟨fn, j, point, hz⟩ | library
  case inr =>
    have control := library.control res
    exact ⟨StackOrder.Passed.library control, Control.suppliedRow_admitted control⟩
  have exec : R.run.result m st f = .ok u evs ctl := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b, body, hi, hn, rfl⟩ := nodeAt?_some hat
  have admitted : (ctl.realizable || ctl.concurrent) = true := by
    have checked := acts
    simp only [stepActs, Bool.and_eq_true] at checked
    exact controlMatches_realizable checked.2
  refine ⟨?_, admitted⟩
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  let d : RowWhole C P Ty := StepRow.whole
    { R := R.run, m, strand := s, st, f, fn, j, b, node, input := a, output := _
      store := u, events := evs, ctl, runs := reach.bare, running := run, point, body
      atNode := hn, state := Realized.stateAt_of (R := R.run) body hi
      out := SeqRun.outAt_of (R := R.run) body (pass.atNode lt).after, result := res }
  exact StackOrder.arguments d

/-- The reference that the binding `x` of the activation holds selects the place `p`,
or selects a range that lies there. -/
def PointsTo (t : Store) (act : ActId) (x : String) (p : Place) : Prop :=
  ∃ v ts, t.root? (.binding act x) = some v ∧ v.targets = some ts ∧ (p ∈ ts ∨ v.basePlace = some p)

theorem referred_points {t : Store} {act : ActId} {x : String} {p : Place} (h : referredPlace t act x = some p) :
    PointsTo t act x p := by
  unfold referredPlace at h
  split at h
  · rename_i q ks found
    cases h
    exact ⟨_, _, found, rfl, .inl List.mem_cons_self⟩
  · rename_i b es ks found
    cases h
    exact ⟨_, _, found, rfl, .inr rfl⟩
  · cases h

/-- What a reference selects, among its targets or its range's place. -/
theorem points_selects {v : Held} {ts : List Place} {p : Place} (h : p ∈ ts ∨ v.basePlace = some p) :
    ExitHistory.Selects ts v.base p.root := by
  rcases h with mem | base
  · exact .inl ⟨p, mem, rfl⟩
  · obtain ⟨b, at_, rfl⟩ := Option.map_eq_some_iff.1 base
    exact .inr ⟨b, at_, rfl⟩

theorem points_place {v : Held} {ts : List Place} {p : Place} (h : p ∈ ts ∨ v.basePlace = some p) :
    p ∈ ts ∨ p ∈ v.support.places := by
  refine h.imp_right fun base => ?_
  obtain ⟨b, at_, rfl⟩ := Option.map_eq_some_iff.1 base
  exact List.mem_append_left _ (List.mem_map.2 ⟨b, Option.mem_toList.2 at_, rfl⟩)

theorem points_places {v : Held} {ts : List Place} {p : Place} (targets : v.targets = some ts)
    (h : p ∈ ts ∨ v.basePlace = some p) : p ∈ v.places := by
  unfold Held.places
  rw [targets]
  exact List.mem_append.2 (points_place h)

/-- The function at the frame's point declares the binding `x` as a value. -/
def ValueAt (R : Realized C P Ty) (k : Frame P) (x : String) : Prop :=
  ∃ fn j b t, R.nodeOf k.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.decl? x = some (t, .own)

/-- What a reference given to the activation `act` points to, above the frames `rest`
of a strand that holds `held`. -/
structure Pointed (R : Realized C P Ty) (held : List ObjId) (act : ActId) (rest : List (Frame P)) (p : Place) :
    Prop where
  ordinary : p.root.isFrozen = false
  reaches : ExitFacts.accessible R.run.order act p.root
  away : ∀ y, p.root ≠ .binding act y
  states : ∀ o, p.root = .state o → o ∈ held ∧ ∃ k ∈ rest, StateHeld.Opened R.run k
  bindings : ∀ a x, p.root = .binding a x → CallerAct R.run a ∨ ∃ k ∈ rest, k.act = a ∧ ValueAt R k x
  constants : ∀ c, p.root = .constant c → ∃ u t, R.run.rootTy [] u (.constant c) = some t

/-- A binding with a type is one that the function of a frame of the stack declares as
a value, or one of the entry's caller. -/
theorem typed_value (reach : R.run.Reached m) {frames : List (Frame P)} {t : Store} {a : ActId} {x : String} {T : Ty}
    (ty : R.run.rootTy frames t (.binding a x) = some T) : CallerAct R.run a ∨ ∃ g ∈ frames, g.act = a ∧ ValueAt R g x := by
  change stackRootTy R.prog R.nodeOf frames t (.binding a x) = some T at ty
  simp only [stackRootTy] at ty
  cases found : frames.find? (·.act == a) with
  | none =>
    simp only [found] at ty
    exact .inl (StackOrder.callerAct_of_typed reach ty)
  | some g =>
    simp only [found] at ty
    refine .inr ⟨g, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, ?_⟩
    cases point : R.nodeOf g.point with
    | none => simp [point] at ty
    | some at_ =>
      obtain ⟨fn, j⟩ := at_
      cases body : R.prog[fn]? with
      | none => simp [point, body] at ty
      | some b =>
        cases decl : b.decl? x with
        | none => simp [point, body, decl] at ty
        | some tm =>
          obtain ⟨t', mode⟩ := tm
          cases mode with
          | ref => simp [point, body, decl] at ty
          | own => exact ⟨fn, j, b, t', point, body, decl⟩

/-- What a reference given to the running activation points to holds no reference. -/
theorem pointed_owned {now : Prop} {K : Machine P → Prop} (reach : R.run.ReachedOver now K m)
    (run : R.run.Running m s st f) (stack : st.frames = f :: fs)
    {held : List ObjId} {act : ActId} {p : Place} (pt : Pointed R held act fs p) {v : Held}
    (get : m.store.get? p = some v) : v.targets = none := by
  obtain ⟨root, path⟩ := p
  cases path with
  | cons i path => exact CutRow.below_owned get
  | nil =>
    cases root with
    | binding a x =>
      rcases pt.bindings a x rfl with caller | ⟨k, mem, rfl, fn, j, b, t, point, body, decl⟩
      · exact FrameSteps.caller_owned reach caller (by rw [← Store.get?_root]; exact get)
      obtain ⟨above, below, frames⟩ := List.append_of_mem mem
      cases targets : v.targets with
      | none => rfl
      | some ts =>
        obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
        have user := Creation.declared_name names body decl
        rw [Store.get?_root] at get
        rcases WaitingWrites.reference_name reach run (g := k) (rest := below) ⟨f :: above, by simp [stack, frames]⟩ point
            body get targets with ⟨t', ref⟩ | ⟨y, _, rfl⟩
        · rw [decl] at ref
          cases ref
        · rw [Creation.entry_machine] at user
          cases user
    | constant c =>
      obtain ⟨u, t, ty⟩ := pt.constants c rfl
      have fits := constantsHeld_fit (s := m.store) (reach.2.2.1.constantsHeld reach.2.2.2.1) ty
      obtain ⟨w, there, _⟩ := holdsFit_get fits (by simp [exemptUnder])
      rw [there] at get
      cases get
      rfl
    | state o => exact StackOrder.object_owned reach (k := .shared) (o := o) get
    | word o => exact False.elim pt.reaches
    | frozen o => cases pt.ordinary

/-- The functions of a call's caller and callee, the names it binds in the callee's
activation, and what the reference it gives each reference parameter may select. -/
theorem call_binds (d : RowDone C P Ty) {entry q : P} {args : List (String × Held)} {dests : List Place}
    (ctl : d.ctl = .call entry args dests q) :
    ∃ k fa cb, d.R.nodeOf q = some (d.fn, k) ∧ d.R.nodeOf entry = some (fa, 0) ∧ d.R.prog[fa]? = some cb ∧
      args.map Prod.fst = cb.boundNames ∧ (args.map Prod.fst).Nodup ∧
      ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.sel? = some z ∧
        argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb x t z = true := by
  obtain ⟨k, fa, cb, next, _, enter, body, _, nodup, _, refs⟩ := rowCallArguments d ctl
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa', _, _, _, _, enter', _, _, names⟩ := callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  rw [enter] at enter'
  obtain rfl := (Prod.mk.inj (Option.some.inj enter')).1
  rw [body] at names
  exact ⟨k, fa, cb, next, enter, body, names, nodup, refs⟩

theorem call_row (reach : R.run.Reached m) (agreed : R.run.AgreedRun m) (run : R.run.Running m s st f)
    (stack : st.frames = f :: fs) {entry q : P} {args : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok u evs (.call entry args dests q)) :
    ∃ fn j k fa cb, R.nodeOf f.point = some (fn, j) ∧ R.nodeOf q = some (fn, k) ∧ R.nodeOf entry = some (fa, 0) ∧
      R.prog[fa]? = some cb ∧ args.map Prod.fst = cb.boundNames ∧ (args.map Prod.fst).Nodup ∧
      ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ args ∧ (entryName x, v) ∈ args ∧ v.sel? = some z ∧
        argPlaced R.tc u (R.run.rootTy st.frames u) cb x t z = true := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed run stack res at'
  obtain ⟨k, fa, cb, next, enter, body, names, nodup, refs⟩ := call_binds d (entry := entry) (args := args)
    (dests := dests) (q := q) rfl
  exact ⟨fn, j, k, fa, cb, at'.point, next, enter, body, names, nodup, refs⟩

/-- A reference that a call gives the activation it begins selects a place under a
root that has a type in the caller's strand. -/
theorem argument_typed (reach : R.run.Reached m) (agreed : R.run.AgreedRun m) (run : R.run.Running m s st f)
    (stack : st.frames = f :: fs) {entry q : P} {args : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok u evs (.call entry args dests q)) {n : Machine P} (after : R.run.Arrived n)
    {s' : StrandId} {st' : Strand P} {g : Frame P} (run' : R.run.Running n s' st' g) (point : g.point = entry)
    {x : String} {v : Held} {ts : List Place} (bound : n.store.root? (.binding g.act x) = some v)
    (targets : v.targets = some ts) (mem : (x, v) ∈ args) {r : Root} (sel : ExitHistory.Selects ts v.base r)
    (plain : ReferencesOrdinary n.store) :
    ∃ T, R.run.rootTy st.frames u r = some T := by
  obtain ⟨_, _, _, fa, cb, _, _, enter, body, names, nodup, refs⟩ := call_row reach agreed run stack res
  have given : ∀ y t, (y, t, BindMode.ref) ∈ cb.params → x = y ∨ x = entryName y → ∃ T, R.run.rootTy st.frames u r = some T := by
    intro y t param is
    obtain ⟨w, z, one, two, sel', typed⟩ := refs y t param
    have there : (x, w) ∈ args := by
      rcases is with rfl | rfl
      · exact one
      · exact two
    obtain rfl : v = w := by
      have := Formed.same_of_nodup_map nodup (x, v) mem (x, w) there rfl
      exact (Prod.mk.inj this).2
    have outside : z.storage.root.isFrozen = false := by
      cases v with
      | owned => cases targets
      | ref q ks =>
        cases sel'
        exact plain _ _ bound q (ref_places.mpr (.inl rfl))
      | range b es ks =>
        cases sel'
        exact plain _ _ bound _ (range_places.mpr (.inr (.inl rfl)))
    exact SharesKept.selects_typed targets sel' (SharesKept.arg_placed outside typed) sel
  have name : x ∈ cb.boundNames := by
    rw [← names]
    exact List.mem_map_of_mem mem
  rcases bound_name_cases name with ⟨t, param⟩ | ⟨y, t, param, is⟩
  rotate_left
  · exact given y t param is
  -- A value parameter holds no reference.
  obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := after.1
  have decl := StructuralRow.param_decl (boundNames_nodup formed (List.mem_of_getElem? body)) param
  have user := Creation.declared_name formed body decl
  obtain ⟨rest, frames⟩ := run'.2.2.2.2.2
  rcases WaitingWrites.reference_name after run' (g := g) (rest := rest) (by rw [frames]; exact List.suffix_refl _)
      (by rw [point]; exact enter) body bound targets with ⟨t', ref⟩ | ⟨y, _, rfl⟩
  · rw [decl] at ref
    cases ref
  · rw [Creation.entry_machine] at user
    cases user

/-- A reference handed to a replacement is typed below the departing
frame. The entry copy selects the same roots as its parameter. -/
theorem transfer_typed (d : RowDone C P Ty) {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (stack : d.st.frames = d.f :: fs)
    (ctl : d.ctl = .tail entry args rel) {x : String} {v : Held} {ts : List Place}
    (mem : (x, v) ∈ args) (targets : v.targets = some ts) {r : Root}
    (sel : ExitHistory.Selects ts v.base r) (plain : ∀ q ∈ v.places, q.root.isFrozen = false) :
    ∃ T, d.R.rootTy fs d.store r = some T := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, _⟩ := d.checkedTail ctl
  have values := d.tailValues rowBoundarySelected ctl
  have nodup : (args.map Prod.fst).Nodup := by rw [bind.names]; exact bind.distinct
  have same : ∀ w, (x, w) ∈ args → v = w := fun w there =>
    (Prod.mk.inj (Formed.same_of_nodup_map nodup (x, v) mem (x, w) there rfl)).2
  have name : x ∈ d.b.boundNames := by
    rw [← bind.names]
    exact List.mem_map_of_mem mem
  rcases bound_name_cases name with ⟨t, param⟩ | ⟨y, t, param, is⟩
  · obtain ⟨w, there, _⟩ := values.1.owned x t param
    rw [same _ there] at targets
    cases targets
  obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies param
  have eq : v = w := same w (by rcases is with rfl | rfl; exact one; exact two)
  subst w
  obtain ⟨z, chosen, typed⟩ := values.2 y t param v one
  have outside : z.storage.root.isFrozen = false := by
    cases v with
    | owned => cases targets
    | ref q ks =>
      cases chosen
      exact plain q (ref_places.mpr (.inl rfl))
    | range b es ks =>
      cases chosen
      exact plain _ (range_places.mpr (.inr (.inl rfl)))
  rw [TailSteps.passed_type (d := d) stack ctl mem targets sel]
  exact SharesKept.selects_typed targets chosen (SharesKept.arg_placed outside typed) sel

/-- At installation, the new references reach only the surviving stack,
its open states, constants and the entry caller. This needs no running
turn of the replacement, whose pending queue still includes the drop. -/
theorem transferred_given (reach : R.run.Reached m) (agreed : R.run.AgreedRun m)
    (run : R.run.Running m s st f) (stack : st.frames = f :: fs)
    {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))}
    (res : R.result m st f = .ok u evs (.tail entry args rel)) {n : Machine P} (after : R.run.Arrived n)
    (store : n.store = bindArgs u (f.origin, (m.counts f.origin).acts) args)
    {x : String} {p : Place} (plain : ReferencesOrdinary n.store)
    (h : PointsTo n.store (f.origin, (m.counts f.origin).acts) x p) :
    Pointed R st.holding (f.origin, (m.counts f.origin).acts) fs p := by
  obtain ⟨v, ts, bound, targets, place⟩ := h
  have ordinary := plain _ v bound
  have reaches := StackOrder.targetsAt after bound targets
  have unbegun : (f.origin, (m.counts f.origin).acts) ∉ m.store.acts := fun inside =>
    Nat.lt_irrefl _ ((PlaceFrame.reached (Realized.run_at.mp reach.2.2.1)).2.2.number _ inside)
  rw [store] at bound
  have mem := EntryKeys.bound_value (StatementBindings.fresh_root reach res unbegun x) bound
  have passes : StackOrder.ArgumentsOutside (f.origin, (m.counts f.origin).acts) args :=
    (row_passes reach run res).1
  have outside := passes (x, v) mem ts targets
  have away : outsideAct (f.origin, (m.counts f.origin).acts) p = true := by
    rcases points_place place with here | here
    · exact List.all_eq_true.mp outside.1 p here
    · exact List.all_eq_true.mp outside.2 p here
  obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach agreed run stack res at'
  have ctl : d.ctl = .tail entry args rel := rfl
  obtain ⟨T, typed⟩ : ∃ T, R.run.rootTy fs u p.root = some T :=
    transfer_typed d stack ctl mem targets (points_selects place) ordinary
  refine ⟨ordinary p (points_places targets place), ?_, fun y same => ?_, fun o root => ?_, fun a y root => ?_,
    fun c root => ?_⟩
  · rcases points_place place with here | here
    · exact reaches.1 p here
    · exact reaches.2 p here
  · simp [outsideAct, same] at away
  · have uses : ExitFacts.UsesState ts v.support o := .inl (root ▸ points_selects place)
    have named := (StateHeld.row_leaves atomicStackHolds reach run stack res).tails entry args rel rfl o
      ⟨x, v, ts, mem, targets, uses⟩
    have ready := FrameSteps.ready (StateHeld.heldTracking atomicStackHolds R.run) reach run.2.1
      (List.mem_of_find?_eq_some run.2.2.1)
    have frames := ready.running run.2.2.2.2.1
    rw [stack] at frames
    simp only [FrameSteps.Stack] at frames
    exact (show StateHeld.NamesHeld R.run _ _ _ _ from frames.1.2.2) o named
  · rw [root] at typed
    exact typed_value reach typed
  · rw [root] at typed
    exact ⟨u, T, typed⟩

/-- What a reference that a call passes to the activation it begins points to, above the
caller's frames. -/
theorem called_given (reach : R.run.Reached m) (agreed : R.run.AgreedRun m) (run : R.run.Running m s st f)
    (stack : st.frames = f :: fs) {entry q : P} {args : List (String × Held)} {dests : List Place}
    (res : R.result m st f = .ok u evs (.call entry args dests q)) {n : Machine P} (after : R.run.Arrived n)
    (store : n.store = bindArgs u (f.origin, (m.counts f.origin).acts) args) {s' : StrandId} {st' : Strand P}
    {g : Frame P} (run' : R.run.Running n s' st' g) (point : g.point = entry)
    (callee : g.act = (f.origin, (m.counts f.origin).acts)) {x : String} {p : Place}
    (plain : ReferencesOrdinary n.store) (h : PointsTo n.store g.act x p) : Pointed R st.holding g.act ({ f with point := q } :: fs) p := by
  obtain ⟨v, ts, bound, targets, place⟩ := h
  have reaches := StackOrder.targetsAt after bound targets
  have unbegun : (f.origin, (m.counts f.origin).acts) ∉ m.store.acts := fun inside =>
    Nat.lt_irrefl _ ((PlaceFrame.reached (Realized.run_at.mp reach.2.2.1)).2.2.number _ inside)
  have mem : (x, v) ∈ args := by
    have there := bound
    rw [store, callee] at there
    exact EntryKeys.bound_value (StatementBindings.fresh_root reach res unbegun x) there
  have outside : outsideAct g.act p = true := by
    have passes : StackOrder.ArgumentsOutside (f.origin, (m.counts f.origin).acts) args :=
      (row_passes reach run res).1
    have passed := passes (x, v) mem ts targets
    rw [callee]
    rcases points_place place with here | here
    · exact List.all_eq_true.mp passed.1 p here
    · exact List.all_eq_true.mp passed.2 p here
  obtain ⟨T, typed⟩ := argument_typed reach agreed run stack res after run' point bound targets mem (points_selects place) plain
  refine ⟨plain _ v bound p (points_places targets place), ?_, fun y same => ?_, fun o root => ?_, fun a y root => ?_,
    fun c root => ?_⟩
  · rcases points_place place with here | here
    · exact reaches.1 p here
    · exact reaches.2 p here
  · simp [outsideAct, same] at outside
  · have uses : ExitFacts.UsesState ts v.support o := .inl (root ▸ points_selects place)
    rcases (StateHeld.row_leaves atomicStackHolds reach run stack res).calls entry args dests q rfl o
      (.inl ⟨x, v, ts, mem, targets, uses⟩) with ⟨held, opened⟩ | named
    · exact ⟨held, _, List.mem_cons_self, opened⟩
    · have ready := FrameSteps.ready (StateHeld.heldTracking atomicStackHolds R.run) reach run.2.1
        (List.mem_of_find?_eq_some run.2.2.1)
      have frames := ready.running run.2.2.2.2.1
      rw [stack] at frames
      simp only [FrameSteps.Stack] at frames
      obtain ⟨held, k, below, opened⟩ := (show StateHeld.NamesHeld R.run _ _ _ _ from frames.1.2.2) o named
      exact ⟨held, k, List.mem_cons_of_mem _ below, opened⟩
  · rw [root] at typed
    rcases typed_value reach typed with caller | ⟨k, inside, act, value⟩
    · exact .inl caller
    refine .inr ?_
    rw [stack] at inside
    rcases List.mem_cons.1 inside with rfl | below
    · obtain ⟨fn, _, _, _, _, here, next, _⟩ := call_row reach agreed run stack res
      obtain ⟨fn', _, b, t, point', body, decl⟩ := value
      rw [here] at point'
      obtain rfl := (Prod.mk.inj (Option.some.inj point')).1
      exact ⟨_, List.mem_cons_self, act, _, _, b, t, next, body, decl⟩
    · exact ⟨k, List.mem_cons_of_mem _ below, act, value⟩
  · rw [root] at typed
    exact ⟨u, T, typed⟩

/-- What a reference that the entry received points to, and that nothing there holds a
reference as the execution starts [PROG-3]. -/
theorem start_pointed {now : Prop} {K : Machine P → Prop} (reach : R.run.ReachedOver now K (Machine.start R.run.code)) {held : List ObjId} {x : String} {p : Place}
    (plain : ReferencesOrdinary (Machine.start R.run.code : Machine P).store)
    (h : PointsTo (Machine.start R.run.code : Machine P).store (Code.entryStart (P := P) R.run.code).act x p) :
    Pointed R held (Code.entryStart (P := P) R.run.code).act [] p ∧
      ∀ v, (Machine.start R.run.code : Machine P).store.get? p = some v → v.targets = none := by
  obtain ⟨v, ts, bound, targets, place⟩ := h
  have reaches := StackOrder.targetsAt reach bound targets
  obtain ⟨_, arg, admits⟩ := StartState.reference bound targets
  have admits := admits p (points_place place)
  have pointed : Pointed R held (Code.entryStart (P := P) R.run.code).act [] p := by
    refine ⟨plain _ v bound p (points_places targets place), ?_, fun y => ?_, fun o root => ?_, fun a y root => ?_,
      fun c root => ?_⟩
    · rcases points_place place with here | here
      · exact reaches.1 p here
      · exact reaches.2 p here
    · exact StartState.outside R.run.code arg (by rw [targets]; exact points_place place) y
    · exact absurd root (StartState.no_state bound targets (points_place place) o)
    · obtain ⟨act, lent⟩ := EntryStart.admits_binding admits root
      refine .inl ⟨act, fun none_ => ?_⟩
      rw [none_] at lent
      cases lent
    · have real := reach.1
      obtain ⟨b, body, _⟩ := reach.2.2.2.2.2
      have args := (StartState.realized real).args b body
      obtain ⟨y, t, param, is⟩ := StartState.reference_names real body arg (by rw [targets]; rfl)
      obtain ⟨w, one, two, _⟩ := entry_pair args.names args.copies param
      have nd := (Code.entryStart_formed (P := P) R.run.code).args
      obtain rfl : v = w := by
        have found := EntryStart.lookup_of_mem nd arg
        rcases is with eq | eq
        · rw [eq, EntryStart.lookup_of_mem nd one] at found
          exact (Option.some.inj found).symm
        · rw [eq, EntryStart.lookup_of_mem nd two] at found
          exact (Option.some.inj found).symm
      obtain ⟨z, sel, typed⟩ := args.selections y t param v one
      have outside : z.storage.root.isFrozen = false := by
        cases v with
        | owned => cases targets
        | ref q ks =>
          cases sel
          exact plain _ _ bound q (ref_places.mpr (.inl rfl))
        | range b es ks =>
          cases sel
          exact plain _ _ bound _ (range_places.mpr (.inr (.inl rfl)))
      obtain ⟨T, ty⟩ := SharesKept.selects_typed targets sel (SharesKept.arg_placed outside typed) (points_selects place)
      rw [root] at ty
      exact ⟨_, T, ty⟩
  exact ⟨pointed, fun v get => pointed_owned reach (StartState.running reach.2.2.1) rfl pointed get⟩

/-- A strand's holding is as it was after a step, or was empty, or is. -/
theorem step_holding (reach : R.run.Reached m) {n : Machine P} (after : R.run.Arrived n) {src : StepSource}
    (step : stepAt R.code R.env m src = some n) {x y : Strand P} (hx : x ∈ m.strands) (hy : y ∈ n.strands)
    (same : y.id = x.id) : y.holding = x.holding ∨ x.holding = [] ∨ y.holding = [] := by
  have listed : ∀ {k : Machine P} {z : Strand P}, R.run.At k → z ∈ k.strands → k.strand? z.id = some z :=
    fun reach mem => strand?_of_nodup reach.strandIds_nodup mem
  have lx := listed reach.2.2.1 hx
  have ly := listed after.2.2.1 hy
  rw [same] at ly
  cases src with
  | strand t =>
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨z, hz, _⟩, _⟩ := stepStrand_next_shape raw
    obtain ⟨⟨z', hz', change⟩, others, _⟩ := holdingChangePoints _ _ _ R.run m n t z reach hz step
    by_cases own : x.id = t
    · rw [own] at lx ly
      obtain rfl := Option.some.inj (hz.symm.trans lx)
      obtain rfl := Option.some.inj (hz'.symm.trans ly)
      rcases change with same | ⟨_, _, _, _, _, _, _, _, empty, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, empty, _⟩
      · exact .inl same
      · exact .inr (.inl empty)
      · exact .inr (.inr empty)
    · obtain ⟨y', hy', keeps⟩ := others x.id x own lx
      obtain rfl := Option.some.inj (hy'.symm.trans ly)
      exact .inl keeps
  | host t =>
    obtain ⟨z, k, dest, writes, next, _, hz, _, _, _, _, strands⟩ := HostCalls.produced_strands step
    rw [strands] at hy
    rcases HostCalls.mem_setL hy with rfl | ⟨hy, _⟩
    · have eq : z.id = x.id := same
      rw [← eq, (HoldingChanges.strand_id hz), hz] at lx
      obtain rfl := Option.some.inj lx
      exact .inl rfl
    · have eq := listed reach.2.2.1 hy
      rw [same, lx] at eq
      obtain rfl := Option.some.inj eq
      exact .inl rfl
  | terminate =>
    rw [HeldLive.terminateStrands step] at hy
    have eq := listed reach.2.2.1 hy
    rw [same, lx] at eq
    obtain rfl := Option.some.inj eq
    exact .inl rfl

end Rows

/-! ## The entry store of a record -/

section Entries

variable {P : Type} [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P}
  {opens : P → List (String × String)} {m : Machine P} {s : StrandId} {act : ActId}

private theorem into_entry : ∀ (as : List (StepArrival P)) (w : ArrivalState P) {r : ArrivalRecord P},
    w.get (s, act) = some r →
      ∃ r', (arrivalsInto joinOf preds opens w as m).get (s, act) = some r' ∧ r'.entry = r.entry
  | [], _, r, h => ⟨r, h, rfl⟩
  | a :: as, w, r, h => by
    obtain ⟨r1, h1, e1⟩ : ∃ r', (arrivalStep joinOf preds opens w a m).get (s, act) = some r' ∧
        r'.entry = r.entry := by
      by_cases same : (s, act) = (a.strand, a.frame.readAct)
      · rw [same] at h ⊢
        rw [step_get_self, h]
        exact ⟨_, rfl, rfl⟩
      · rw [step_get_other w a m same]
        exact ⟨r, h, rfl⟩
    obtain ⟨r2, h2, e2⟩ := into_entry as (arrivalStep joinOf preds opens w a m) h1
    exact ⟨r2, h2, e2.trans e1⟩

private theorem into_first : ∀ (as : List (StepArrival P)) (w : ArrivalState P),
    (∀ r, w.get (s, act) = some r → r.entry = m.store) →
      ∀ r, (arrivalsInto joinOf preds opens w as m).get (s, act) = some r → r.entry = m.store
  | [], _, h => h
  | a :: as, w, h => by
    refine into_first as (arrivalStep joinOf preds opens w a m) fun r hr => ?_
    by_cases same : (s, act) = (a.strand, a.frame.readAct)
    · rw [same] at h hr
      rw [step_get_self] at hr
      obtain rfl := Option.some.inj hr
      cases found : w.get (a.strand, a.frame.readAct) with
      | none => rfl
      | some r0 => exact h r0 found
    · rw [step_get_other w a m same] at hr
      exact h r hr

end Entries

/-! ## An execution -/

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- A record keeps its entry store. -/
theorem record_kept (m m0 : Machine SourcePt) (before : List (Machine SourcePt)) {s : StrandId} {act : ActId}
    {r : ArrivalRecord SourcePt} (h : recordOf R src (m0 :: before) s act = some r) :
    ∃ r', recordOf R src (m :: m0 :: before) s act = some r' ∧ r'.entry = r.entry := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) before m0
  have old : R.recordsOf src (m0 :: before) = some w := hw
  have new : R.recordsOf src (m :: m0 :: before) = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
      (R.symbolic src).opens w (stepArrivals m0 m) m) := recordsAt_cons hw
  unfold recordOf at h ⊢
  rw [old, Option.bind_some] at h
  rw [new, Option.bind_some]
  exact into_entry _ _ h

/-- A record made at the newest machine has that machine's store as its entry. -/
theorem record_first (m : Machine SourcePt) (prior : List (Machine SourcePt)) {s : StrandId} {act : ActId}
    (none_ : ∀ m0 before, prior = m0 :: before → recordOf R src prior s act = none) {r : ArrivalRecord SourcePt}
    (h : recordOf R src (m :: prior) s act = some r) : r.entry = m.store := by
  cases prior with
  | nil =>
    have new : R.recordsOf src [m] = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens [] (startArrivals m) m) := recordsAt_one m
    unfold recordOf at h
    rw [new, Option.bind_some] at h
    exact into_first _ _ (fun _ h => by simp [ArrivalState.get] at h) r h
  | cons m0 before =>
    have none_ := none_ m0 before rfl
    obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) before m0
    have old : R.recordsOf src (m0 :: before) = some w := hw
    have new : R.recordsOf src (m :: m0 :: before) = some (arrivalsInto (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens w (stepArrivals m0 m) m) := recordsAt_cons hw
    unfold recordOf at h none_
    rw [old, Option.bind_some] at none_
    rw [new, Option.bind_some] at h
    exact into_first _ _ (fun r hr => by rw [none_] at hr; cases hr) r h

/-- An activation no machine up to the newest had numbered was in none before. -/
theorem unallocated {C : Type} [Code C SourcePt] {c : C} {a : ActId} : ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
    Execution c env (m :: prior) → ¬ FrameStep.Allocated m a →
      ∀ n later, (n :: later) <:+ (m :: prior) → ¬ FrameStep.Allocated n a := by
  intro prior
  induction prior with
  | nil =>
    intro m _ no n later sub
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact no
    · have := shorter.length_le
      simp at this
  | cons m0 before ih =>
    intro m ex no n later sub
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      exact no
    · obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
      exact ih m0 earlier (fun al => no (allocated_along (newest_reached earlier) (.step _ _ _ _ step (.refl _)) al))
        n later shorter

/-- What the record of the activation of the frame `g`, above the frames `rest` of a
strand that holds `held`, says of the references the activation was given, and of the
objects' states, in the store it began in. -/
def Given (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) {C Ty : Type} [Code C SourcePt]
    [DecidableEq Ty] (Q : Realized C SourcePt Ty) (held : List ObjId) (g : Frame SourcePt)
    (rest : List (Frame SourcePt)) : Prop :=
  ∃ r, recordOf R src ms g.act.1 g.act = some r ∧
    (∀ x p, PointsTo r.entry g.act x p → Pointed Q held g.act rest p ∧ ∀ v, r.entry.get? p = some v → v.targets = none) ∧
    ∀ o v, r.entry.root? (.state o) = some v → v.targets = none

variable {w : Witness R} {permits : HostPermits}

/-- An activation the newest step began has that machine's store as its entry. -/
theorem born_given {m : Machine SourcePt} (h : LandsAt w permits src env entryStart received m)
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src entryStart received) env (m :: prior))
    {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (fresh : ∀ m0 before, prior = m0 :: before → ¬ FrameStep.Allocated m0 g.act)
    {held : List ObjId} {rest : List (Frame SourcePt)}
    (facts : ∀ x p, PointsTo m.store g.act x p → Pointed (w.realized src env entryStart received) held g.act rest p ∧
      ∀ v, m.store.get? p = some v → v.targets = none) : Given R src (m :: prior) (w.realized src env entryStart received) held g rest := by
  have own := Began.ready_id h ready
  have some_ := ready_recorded ex ready
  rw [read_ready h ready] at some_
  obtain ⟨r, record⟩ := Option.isSome_iff_exists.1 some_
  have entry : r.entry = m.store := by
    refine record_first m prior (fun m0 before eq => ?_) record
    subst eq
    obtain ⟨_, earlier⟩ := execution_tail ex
    cases found : recordOf R src (m0 :: before) s g.act with
    | none => rfl
    | some r0 =>
      obtain ⟨made, later, f', left, _⟩ := left_from (joinOf := (R.symbolic src).joinOf)
        (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens) before m0 earlier s g.act r0 found
      have reachMade : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) made :=
        newest_reached (execution_suffix _ _ _ earlier left.1)
      have act : f'.act = g.act := by
        rw [← read_ready (h.earlier ex left.1).toLandsAt left.2.1, left.2.2.1]
      refine absurd ?_ (unallocated before m0 earlier (fresh m0 before rfl) made later left.1)
      obtain ⟨_, z, hz, _, _, _, rest', frames⟩ := left.2.1
      exact frame_allocated reachMade (List.mem_of_find?_eq_some hz)
        (mem_framed.2 ⟨f', by rw [frames]; exact List.mem_cons_self, act⟩)
  refine ⟨r, by rw [own]; exact record, ?_, ?_⟩
  · rw [entry]
    exact facts
  · rw [entry]
    exact fun o v at_ => StackOrder.object_owned h.landed.arrived (k := .shared) (o := o) at_

/-- A replacement already has its arguments while the old frame's jobs
are pending. At that point the reader uses the current store. -/
structure Awaiting (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] (Q : Realized C SourcePt Ty)
    (y : Strand SourcePt) (g : Frame SourcePt) (rest : List (Frame SourcePt)) : Prop where
  top : y.frames = g :: rest
  due : y.pending ≠ []
  mode : y.mode = .run
  active : y.completed = false
  actor : g.act.1 = y.id
  absent : recordOf R src (m :: prior) g.act.1 g.act = none
  points : ∀ x p, PointsTo m.store g.act x p → Pointed Q y.holding g.act rest p
  jobs : ∃ old, g.act ≠ old ∧ ∀ j ∈ y.pending, EntryRecords.Cleanup old j

def Offered (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] (Q : Realized C SourcePt Ty)
    (y : Strand SourcePt) (g : Frame SourcePt) (rest : List (Frame SourcePt)) : Prop :=
  Given R src (m :: prior) Q y.holding g rest ∨ Awaiting R src m prior Q y g rest

private theorem still_absent {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: m0 :: before))
    {y : Strand SourcePt} (mem : y ∈ m.strands) (due : y.pending ≠ []) {a : ActId} (actor : a.1 = y.id)
    (absent : recordOf R src (m0 :: before) a.1 a = none) :
    recordOf R src (m :: m0 :: before) a.1 a = none := by
  cases found : recordOf R src (m :: m0 :: before) a.1 a with
  | none => rfl
  | some r =>
    obtain ⟨n, later, f, ⟨sub, ready, same, _⟩, _⟩ := left_from
      (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
      (opens := (R.symbolic src).opens) _ m ex a.1 a r found
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · cases eq
      obtain ⟨_, z, look, _, empty, _⟩ := ready
      rw [actor, strand?_of_nodup (strandIds_nodup (newest_reached ex)) mem] at look
      cases look
      exact (due empty).elim
    obtain ⟨q, old⟩ := record_of_ready (joinOf := (R.symbolic src).joinOf)
      (preds := (R.symbolic src).preds) (opens := (R.symbolic src).opens)
      before m0 (execution_tail ex).2 n later a.1 f shorter ready
    change recordOf R src (m0 :: before) a.1 f.readAct = some q at old
    rw [same, absent] at old
    cases old

/-- The pending strand cannot run a row. Its own cleanup and the other
strands leave the replacement's bindings and holdings intact. -/
theorem Awaiting.next {m m0 : Machine SourcePt} {before : List (Machine SourcePt)}
    (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: m0 :: before))
    {x y : Strand SourcePt} (mem : y ∈ m.strands) (hx : x ∈ m0.strands)
    {g k : Frame SourcePt} {rest : List (Frame SourcePt)}
    (sub : (g :: rest) <:+ y.frames) (same : y.id = x.id)
    (wait : Awaiting R src m0 before (w.realized src env entryStart received) x k rest)
    (alive : y.pending = [] → m.ended = none) :
    Offered R src m (m0 :: before) (w.realized src env entryStart received) y g rest := by
  obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
  have reach := newest_reached earlier
  obtain ⟨_, owned, run, next⟩ := h.landed.back reach step
  have found := strand?_of_nodup (strandIds_nodup reach) hx
  have after := strand?_of_nodup (strandIds_nodup (newest_reached ex)) mem
  rw [same] at after
  obtain ⟨old, ne, jobs⟩ := wait.jobs
  have keep : y.frames = x.frames ∧ y.mode = .run ∧ y.completed = false ∧
      y.holding = x.holding ∧ (∀ j ∈ y.pending, EntryRecords.Cleanup old j) ∧
      ∀ z, m.store.root? (.binding k.act z) = m0.store.root? (.binding k.act z) := by
    by_cases own : from_ = .strand x.id
    · subst from_
      have by_ : stepBy (R.started src entryStart received) env m0 x.id = some m := step
      have queue := EntryRecords.pending_jobs found after wait.due jobs by_
      obtain ⟨holding, kept⟩ := EntryRecords.pending_preserved owned (running_of_stepAt step) found after wait.due jobs by_
      have fixed : Frozen x y := by
        cases hp : x.pending with
        | nil => exact (wait.due hp).elim
        | cons p ps =>
          obtain ⟨u, e, raw, done⟩ := ReplaySteps.pendingNext by_ found hp
          rw [done, ReplaySteps.commit_strand] at after
          rcases ReplaySteps.pending_strands raw with ⟨_, _, _, strands⟩ | ⟨_, _, strands⟩
          all_goals
            have eq := Option.some.inj (after.symm.trans (ReplaySteps.found found (by exact rfl) strands))
            rw [eq]
          · exact fun _ mode => ⟨rfl, mode, fun _ => rfl⟩
          · refine fun _ mode => ⟨rfl, mode, fun frames => ?_⟩
            change (x.completed || (x.frames.isEmpty && ps.isEmpty)) = x.completed
            simp [List.isEmpty_iff, frames]
      obtain ⟨frames, mode, active⟩ := fixed wait.due wait.mode
      exact ⟨frames, mode, (active (by rw [wait.top]; simp)).trans wait.active, holding, queue,
        fun z => kept.roots (.binding k.act z) ⟨wait.actor, fun _ eq => ne (Root.binding.inj eq).1⟩⟩
    have unchanged := Option.some.inj (after.symm.trans (CallProof.other_step reach step found wait.mode own))
    have away : from_ ≠ .host x.id := by
      intro host
      subst from_
      obtain ⟨z, _, _, _, _, _, here, _, _, _, mode, _⟩ := HostCalls.produced_strands step
      obtain rfl := Option.some.inj (here.symm.trans found)
      rw [wait.mode] at mode
      cases mode
    have kept := source_keeps owned run next step own away found (by rw [wait.top]; simp)
    rw [unchanged]
    exact ⟨rfl, wait.mode, wait.active, rfl, jobs, fun z => kept.root (.binding k.act z) wait.actor⟩
  obtain ⟨frames, mode, active, hold, queue, copies⟩ := keep
  have top := frames.trans wait.top
  rw [top] at sub
  rcases List.suffix_cons_iff.1 sub with eq | shorter
  rotate_left
  · exact (Nat.not_succ_le_self rest.length shorter.length_le).elim
  have equal := (List.cons.inj eq).1
  subst g
  have points : ∀ z p, PointsTo m.store k.act z p →
      Pointed (w.realized src env entryStart received) y.holding k.act rest p := by
    rintro z p ⟨v, ts, binding, targets, at_⟩
    rw [copies] at binding
    rw [hold]
    exact wait.points z p ⟨v, ts, binding, targets, at_⟩
  have actor := wait.actor.trans same.symm
  by_cases empty : y.pending = []
  · have ready := ready_of_mem (strandIds_nodup (newest_reached ex)) mem (alive empty) active empty mode top
    have some_ := ready_recorded ex ready
    rw [read_ready h ready, ← actor] at some_
    obtain ⟨r, record⟩ := Option.isSome_iff_exists.1 some_
    have entry := record_first m (m0 :: before) (fun _ _ _ => wait.absent) record
    have running : RunningFrame (R.started src entryStart received) env m y.id y k :=
      ⟨newest_reached ex, alive empty, by rw [same]; exact after, empty, mode, rest, top⟩
    refine .inl ⟨r, record, ?_, ?_⟩
    · rw [entry]
      exact fun z p at_ => ⟨points z p at_, fun v get =>
        pointed_owned h.landed.arrived (Realized.run_running.mpr running) top (points z p at_) get⟩
    · rw [entry]
      exact fun o v at_ => StackOrder.object_owned h.landed.arrived (k := .shared) (o := o) at_
  exact .inr ⟨top, empty, mode, active, actor, still_absent ex mem empty actor wait.absent,
    points, old, ne, queue⟩

/-- Each frame has its recorded entry facts or is awaiting its first
ready row with the transferred references already bound. -/
theorem given :
    ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt), LandsAt w permits src env entryStart received m →
      Execution (R.started src entryStart received) env (m :: prior) →
      m.ended = none → ∀ y ∈ m.strands, ∀ g rest, (g :: rest) <:+ y.frames →
        Offered R src m prior (w.realized src env entryStart received) y g rest := by
  intro prior
  induction prior with
  | nil =>
    intro m h ex live y mem g rest sub
    have start : m = Machine.start (R.started src entryStart received) := ex
    have reach := h.landed.arrived
    subst start
    obtain rfl := List.mem_singleton.1 mem
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    rotate_left
    · have := shorter.length_le
      simp at this
    cases eq
    left
    refine born_given h ex (s := []) ⟨rfl, _, rfl, rfl, rfl, rfl, [], rfl⟩ (fun _ _ eq => nomatch eq) ?_
    exact fun x p at_ => start_pointed (R := w.realized src env entryStart received) reach
      (h.frozenUnread _ h.reaches).1 at_
  | cons m0 before ih =>
    intro m h ex live y mem g rest sub
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    have h0 := h.earlier ex (List.suffix_refl _)
    obtain ⟨reach0, agreed0⟩ := h0.owned
    have reach := h.landed.arrived
    have step' : stepAt (w.realized src env entryStart received).code (w.realized src env entryStart received).env m0 from_ = some m := step
    -- The frames a strand had keep what they were given.
    have stays : ∀ x ∈ m0.strands, (∃ k, (k :: rest) <:+ x.frames ∧ k.act = g.act) →
        Offered R src m (m0 :: before) (w.realized src env entryStart received) y g rest := by
      rintro x hx ⟨k, below, act⟩
      have idy := ExitHistory.frame_ids reach live mem g (sub.subset List.mem_cons_self)
      have idx := ExitHistory.frame_ids reach0 live0 hx k (below.subset List.mem_cons_self)
      rcases ih m0 h0.toLandsAt earlier live0 x hx k rest below with ⟨r, record, facts, objects⟩ | wait
      rotate_left
      · exact Awaiting.next h ex mem hx sub (by rw [← idy, ← idx, act]) wait (fun _ => live)
      left
      rw [act] at record facts
      obtain ⟨r', record', entry⟩ := record_kept m m0 before record
      refine ⟨r', record', fun z p at_ => ?_, by rw [entry]; exact objects⟩
      rw [entry] at at_ ⊢
      obtain ⟨pointed, owned⟩ := facts z p at_
      refine ⟨{ pointed with states := fun o root => ?_ }, owned⟩
      obtain ⟨held, q, qmem, opened⟩ := pointed.states o root
      refine ⟨?_, q, qmem, opened⟩
      rcases step_holding reach0 reach step' hx mem (by rw [← idy, ← idx, act]) with same | none_ | none_
      · rw [same]
        exact held
      · rw [none_] at held
        cases held
      · have stack := (atomicStackHolds _ _ _ (w.realized src env entryStart received).run m y.id y reach live
          (strand_listed (R := w.realized src env entryStart received) (Realized.run_at.mp reach.2.2.1) mem rfl)).1
        rw [none_] at stack
        exact absurd opened (StateHeld.closed_opened
          (StateRuns.closed_stack _ stack q (sub.subset (List.mem_cons_of_mem _ qmem))))
    have kept : ∀ x ∈ m0.strands, Kept x.frames y.frames →
        Offered R src m (m0 :: before) (w.realized src env entryStart received) y g rest :=
      fun x hx same => stays x hx (same g rest sub)
    by_cases row : ∃ t z, from_ = .strand t ∧ m0.strand? t = some z ∧ z.pending = [] ∧ z.mode = .run
    rotate_left
    · -- No row runs, so no activation begins.
      rcases step_moves step y mem with old | ⟨x, hx, ⟨move, _⟩ | ⟨_, _, _, _, _, _, _, opened, _⟩⟩
      · exact kept y old (.refl _)
      · refine kept x hx (move_kept move ?_)
        rintro a ⟨_, _, owes, mode, t, rfl, hz⟩
        exact row ⟨t, x, rfl, hz, owes, mode⟩
      · obtain ⟨_, _, owes, mode, t, rfl, hz⟩ := opened
        exact absurd ⟨t, x, rfl, hz, owes, mode⟩ row
    obtain ⟨t, z, rfl, hz, owes, mode⟩ := row
    obtain ⟨u, es, raw⟩ := stepBy_next step
    have eq : m = commit u es := ReplaySteps.commitOf step raw
    have zmem := List.mem_of_find?_eq_some hz
    have hy : y ∈ u.strands := by
      rw [eq] at mem
      exact mem
    cases frames : z.frames with
    | nil =>
      obtain ⟨going, ⟨z', here, live_⟩, room⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (hz.symm.trans here)
      unfold stepStrand at raw
      simp only [going, hz, room, live_, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
      unfold rowStep at raw
      simp only [frames] at raw
      cases raw
    | cons f fs =>
      obtain ⟨store, evs, ctl, stamp, windows, exec, control⟩ := ReplaySteps.rowRawWith raw hz owes mode frames
      have running : (w.realized src env entryStart received).run.Running m0 t z f :=
        ⟨⟨reach0.2.2.1, rfl, Realized.run_calm⟩, live0, hz, owes, mode, fs, frames⟩
      have res : (w.realized src env entryStart received).result m0 z f = .ok store evs ctl := exec
      have counts : ∀ o, (m0.afterStampedRow z.id store evs stamp).counts o = m0.counts o :=
        ReplaySteps.stamped_counts _ _ _ _ _
      have stores : m.store = u.store := by
        rw [eq]
        rfl
      obtain ⟨_, ⟨z', here, going⟩, _⟩ := stepStrand_next_shape raw
      obtain rfl := Option.some.inj (hz.symm.trans here)
      have look := strand_listed (R := w.realized src env entryStart received) (Realized.run_at.mp reach.2.2.1) mem rfl
      rcases row_after (st := { z with steps := z.steps + 1, windows }) frames (row_passes reach0 running res).2 control y hy with
        old | after
      · rw [ReplaySteps.stamped_strands] at old
        exact kept y old (.refl _)
      cases after with
      | kept same => exact kept z zmem same
      | @tail entry args rel eqc eqy =>
        subst eqc
        rw [counts] at eqy
        have bound : m.store = bindArgs store (f.origin, (m0.counts f.origin).acts) args := by
          rw [stores, Strands.tail_store control, counts, Machine.afterStampedRow_store]
        let fresh : Frame SourcePt :=
          { point := entry, act := (f.origin, (m0.counts f.origin).acts), dests := f.dests, origin := f.origin }
        have top : y.frames = fresh :: fs := by rw [eqy]
        have within := sub
        rw [top] at within
        rcases List.suffix_cons_iff.1 within with eqs | shorter
        · obtain ⟨hg, hr⟩ := List.cons.inj eqs
          subst g
          subst rest
          have due : y.pending ≠ [] := by rw [eqy]; simp
          have new : ¬ FrameStep.Allocated m0 fresh.act := fun al => Nat.lt_irrefl _ al.1
          have replaced : Replaced (R.started src entryStart received) m0 m y.id fresh y.pending y.holding := by
            rcases step_frames (never_overlaps h0) step y mem with
              ⟨x, hx, ⟨_, keptActs⟩, _⟩ | ⟨a, below, eq, _, _, began, _⟩
            · obtain ⟨k, hk, same⟩ := keptActs fresh (by rw [top]; exact List.mem_cons_self)
              exact (new (frame_allocated (newest_reached earlier) hx (mem_framed.2 ⟨k, hk, same⟩))).elim
            rw [top] at eq
            injection eq with head _
            rcases began with ⟨empty, _⟩ | replaced
            · exact (due empty).elim
            rwa [head]
          obtain ⟨actor, jobs⟩ := EntryRecords.initial_cleanup h0 replaced
          refine .inr ⟨top, due, by rw [eqy]; exact mode, by rw [eqy]; exact going, actor,
            still_absent ex mem due actor ?_, fun x p points => ?_, jobs⟩
          · cases old : recordOf R src (m0 :: before) fresh.act.1 fresh.act with
            | none => rfl
            | some r => exact (new (EntryRecords.recorded_numbered h0.toLandsAt earlier old)).elim
          · have hold : y.holding = z.holding := by rw [eqy]
            rw [hold]
            exact transferred_given reach0 agreed0 running frames res reach bound
              (h.frozenUnread m h.reaches).1 points
        · exact stays z zmem ⟨g, by rw [frames]; exact shorter.trans (List.suffix_cons _ _), rfl⟩
      | @call entry q args dests eqc eqy =>
        subst eqc
        rw [counts] at eqy
        have bound : m.store = bindArgs store (f.origin, (m0.counts f.origin).acts) args := by
          rw [stores, call_store control, counts, ReplaySteps.stamped_store]
        have hold : y.holding = z.holding := by rw [eqy]
        have framed_ : y.frames = { point := entry, act := (f.origin, (m0.counts f.origin).acts), dests, origin := f.origin } ::
            { f with point := q } :: fs := by rw [eqy]
        have within := sub
        rw [framed_] at within
        rcases List.suffix_cons_iff.1 within with eqs | shorter
        · cases eqs
          have owes' : y.pending = [] := by rw [eqy]; exact owes
          have mode' : y.mode = .run := by rw [eqy]; exact mode
          have ready : Ready m y.id { point := entry, act := (f.origin, (m0.counts f.origin).acts), dests, origin := f.origin } :=
            ⟨live, y, look, by rw [eqy]; exact going, owes', mode', _, framed_⟩
          have running' : (w.realized src env entryStart received).run.Running m y.id y
              { point := entry, act := (f.origin, (m0.counts f.origin).acts), dests, origin := f.origin } :=
            ⟨⟨reach.2.2.1, rfl, Realized.run_calm⟩, live, look, owes', mode', _, framed_⟩
          left
          refine born_given h ex ready (fun m1 before' e => ?_) fun x p at_ => ?_
          · cases e
            exact fun al => Nat.lt_irrefl _ al.1
          · have pointed := called_given reach0 agreed0 running frames res reach bound running' rfl rfl
              (h.frozenUnread m h.reaches).1 at_
            rw [hold]
            exact ⟨pointed, fun v get => pointed_owned reach running' framed_ pointed get⟩
        · -- The frames from the caller down were there.
          refine stays z zmem ?_
          rw [frames]
          exact Kept.head (f := f) (f' := { f with point := q }) rfl g rest shorter
      | @start entry q args dest walk eqc eqy =>
        subst eqc
        rw [counts] at eqy
        have framed_ : y.frames = [{ point := entry, act := (f.origin ++ [(m0.counts f.origin).started], 0)
                                     origin := f.origin ++ [(m0.counts f.origin).started] }] := by rw [eqy]
        rw [framed_] at sub
        rcases List.suffix_cons_iff.1 sub with eqs | shorter
        rotate_left
        · have := shorter.length_le
          simp at this
        cases eqs
        have fresh : ¬ FrameStep.Allocated m0 (f.origin ++ [(m0.counts f.origin).started], 0) := fun al =>
          FrameReach.notReserved m0 f.origin al.2
        left
        refine born_given h ex (s := y.id) ⟨live, y, look, by rw [eqy], by rw [eqy], by rw [eqy], [], framed_⟩
          (fun m1 before' e => ?_) fun x p at_ => ?_
        · cases e
          exact fresh
        · obtain ⟨v, ts, there, targets, _⟩ := at_
          have bound : m.store = bindArgs store (f.origin ++ [(m0.counts f.origin).started], 0) args := by
            rw [stores, start_store control, counts, ReplaySteps.stamped_store]
          have unbegun : (f.origin ++ [(m0.counts f.origin).started], 0) ∉ m0.store.acts := fun inside =>
            Nat.lt_irrefl _ ((PlaceFrame.reached (Realized.run_at.mp reach0.2.2.1)).2.2.child _ _ inside)
          have passes : ∀ z ∈ args, z.2.targets = none := (row_passes reach0 running res).1
          have there' : (bindArgs store (f.origin ++ [(m0.counts f.origin).started], 0) args).root?
              (.binding (f.origin ++ [(m0.counts f.origin).started], 0) x) = some v := by
            rw [← bound]
            exact there
          have none_ := passes (x, v)
            (EntryKeys.bound_value (StatementBindings.fresh_root reach0 res unbegun x) there')
          rw [show v.targets = none from none_] at targets
          cases targets

end Execution

end DescribeProof.Parameters

end Kernel
